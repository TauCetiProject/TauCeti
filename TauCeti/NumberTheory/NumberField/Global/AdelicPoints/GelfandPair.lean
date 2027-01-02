/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution.Descent
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut
import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic

/-!
# Gelfand pairs at almost all places

Let `R` be a Dedekind domain with fraction field `K` of characteristic zero, for instance the ring
of integers of a number field, and let `G` be a quasi-split reductive group over `K`, with a Borel
subgroup `B` over `K` and a maximal torus `T ⊆ B` over `K`. Let `𝓗` be an integral model of `G`
away from a set of places. This file applies Gelfand's trick to the subgroups `𝓗(𝒪_v)` of
`G(K_v)`, at almost all finite places `v` at once.

The group `G` has an involution `θ` over `K` which inverts `T`
(`TauCeti.HopfIdeal.IsBorel.exists_iso_symm_eq_and_mapDomain_eq_inv`). It extends to the model
outside a finite set of places, so it preserves `𝓗(𝒪_v)` at almost all `v`. If
`G(K_v) = 𝓗(𝒪_v) T(K_v) 𝓗(𝒪_v)`, then `θ(g)⁻¹` lies in the double coset of `g` for every
`g ∈ G(K_v)`. So the Hecke algebra of `(G(K_v), 𝓗(𝒪_v))` is commutative, `(G(K_v), 𝓗(𝒪_v))` is a
Gelfand pair, and the vectors fixed by `𝓗(𝒪_v)` in an irreducible admissible representation of
`G(K_v)` form a space of dimension at most one. Neither the Satake transform nor the structure of
`G` over the maximal unramified extension of `K_v` is used, and `G` need not be semisimple.

The equality `G(K_v) = 𝓗(𝒪_v) T(K_v) 𝓗(𝒪_v)` is a **hypothesis** of these theorems, for almost all
`v`. It is part of the Cartan decomposition for the hyperspecial subgroup `𝓗(𝒪_v)`. For one place it
follows from `TauCeti.IntegralModel.SmoothModel.integralPoints_mul_levi_mul_integralPoints_eq_univ`
if `T` is the centralizer of a cocharacter of the model that defines opposite parabolic subgroups
over `𝒪_v`.

The theorems are stated for the subgroups `TauCeti.IntegralModel.SIntegerModel.level` of `G(K_v)`.
This is `𝓗(𝒪_v)` where the model is defined, and the whole group at the other places.

The root datum of `G` is given as a model on the torus `T_L`, where `L` is a finite Galois extension
of `K` which splits `T`. The existence of `θ` over `L` is proved from it.

The commutativity of the Hecke algebras at almost all places is the hypothesis of the theorem
`IsIrreducible.eventually_existsUnique_hasSphericalCharacter_level` in the namespace
`TauCeti.GKModule.CommutingAction`, which gives the spherical characters of an irreducible
automorphic representation at almost all places.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.eventually_exists_mapDomain_inv_eq_mul_mul`: the double coset
  condition at almost all places, for an endomorphism of any affine group that inverts a set `T v`
  of points with `G(K_v) = 𝓗(𝒪_v) (T v) 𝓗(𝒪_v)`.

The following are in the namespace `TauCeti.HopfIdeal.IsBorel`, for a quasi-split reductive group.

* `exists_iso_eventually_exists_mapDomain_inv_eq_mul_mul`: one involution of `G` over `K` satisfies
  the double coset condition at almost all places.
* `eventually_isMulCommutative_heckeFunctionAlgebra_level`: the Hecke algebras are commutative, for
  coefficients in any commutative semiring.
* `eventually_isGelfandPair_level`: the Gelfand pairs.
* `eventually_finrank_invariants_level_le_one`: the spherical line.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3 and §3.9.
* D. Flath, *Decomposition of representations into tensor products*, in the same volume, 179–183.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 3.4 and §7.1.
-/

public section

open CategoryTheory Filter IsDedekindDomain MeasureTheory
open Representation TauCeti.AdelicPoints TauCeti.IntegralModel
open scoped Pointwise

namespace TauCeti.IntegralModel.SIntegerModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- **Gelfand's double coset condition at almost all places.** Let `M` be a model of an affine group
`G` away from a set of places, and let `θ` be the coordinate map of an endomorphism of `G` over `K`.
Suppose that for almost all `v` it inverts the elements of a set `T v` of points of `G` over `K_v`
with `G(K_v) = M(𝒪_v) (T v) M(𝒪_v)`. Then for almost all `v` the image of `g⁻¹` lies in
`M(𝒪_v) g M(𝒪_v)` for every `g ∈ G(K_v)`. -/
theorem eventually_exists_mapDomain_inv_eq_mul_mul {θ : H →ₐc[K] H}
    {T : ∀ v, Set (LocalPoints R K H v)}
    (hT : ∀ᶠ v in cofinite, ∀ t ∈ T v, BialgHom.mapDomain θ t = t⁻¹)
    (hcartan : ∀ᶠ v in cofinite, (M.level v : Set (LocalPoints R K H v)) * T v *
      (M.level v : Set (LocalPoints R K H v)) = Set.univ) :
    ∀ᶠ v in cofinite, ∀ g : LocalPoints R K H v,
      ∃ a ∈ M.level v, ∃ b ∈ M.level v, BialgHom.mapDomain θ g⁻¹ = a * g * b := by
  obtain ⟨S₀, hS₀⟩ := M.exists_finset_forall_localPoints_le_comap M θ
  filter_upwards [hT, hcartan, S₀.eventually_cofinite_notMem] with v hT hv hv₀ g
  by_cases hvS : v ∈ S
  -- At a place of `S` the level is the whole group.
  · rw [M.level_of_mem hvS]
    exact ⟨_ * g⁻¹, trivial, 1, trivial, by rw [inv_mul_cancel_right, mul_one]⟩
  have hg : g ∈ (M.level v : Set (LocalPoints R K H v)) * T v *
      (M.level v : Set (LocalPoints R K H v)) := hv ▸ Set.mem_univ g
  obtain ⟨_, ⟨x, hx, t, ht, rfl⟩, y, hy, rfl⟩ := hg
  refine Subgroup.exists_map_inv_eq_mul_mul_of_mem_doubleCoset (t := t) (fun k hk ↦ ?_) (hT t ht)
    (DoubleCoset.mem_doubleCoset.mpr ⟨x, hx, y, hy, rfl⟩)
  rw [M.level_of_notMem hvS] at hk ⊢
  exact hS₀ v hv₀ hvS hvS hk

end TauCeti.IntegralModel.SIntegerModel

namespace TauCeti.HopfIdeal.IsBorel

universe u w

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K] {H : CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  {S : Set (HeightOneSpectrum R)} {L : Type u} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {B I : HopfIdeal K H} {r : ℕ}
  {T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r} {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {Ψ : RootDatum ι X Y} {b : Ψ.Base}

section
variable (hB : B.IsBorel K H)
  (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) (hBI : B ≤ I)
  (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)
  (D : T.RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B) b)
  (M : SIntegerModel R K H S)
  (hcartan : ∀ᶠ v in cofinite, (M.level v : Set (LocalPoints R K H v)) *
    (CommHopfAlgCat.quotientPointsSubgroup H I (.of K (v.adicCompletion K)) :
      Set (LocalPoints R K H v)) * (M.level v : Set (LocalPoints R K H v)) = Set.univ)
include hB hH hBI hT D hcartan

/-- **One involution for Gelfand's trick at almost all places.** Let `G` be a reductive group over
`K` with a Borel subgroup `B` over `K` containing a maximal torus `T`, defined by `I`, and let `M`
be a model of `G` away from a set of places. If `G(K_v) = M(𝒪_v) T(K_v) M(𝒪_v)` for almost all `v`,
then `G` has an involution over `K` that sends `g⁻¹` into `M(𝒪_v) g M(𝒪_v)` for almost all `v` and
every `g ∈ G(K_v)`. -/
theorem exists_iso_eventually_exists_mapDomain_inv_eq_mul_mul :
    ∃ θ : H ≅ H, θ.symm = θ ∧ ∀ᶠ v in cofinite, ∀ g : LocalPoints R K H v,
      ∃ a ∈ M.level v, ∃ b ∈ M.level v, BialgHom.mapDomain θ.hom.hom g⁻¹ = a * g * b := by
  obtain ⟨θ, hθ, hinv⟩ := hB.exists_iso_symm_eq_and_mapDomain_eq_inv hH hBI T hT D
  exact ⟨θ, hθ, M.eventually_exists_mapDomain_inv_eq_mul_mul
    (.of_forall fun v t ht ↦ hinv (v.adicCompletion K) t ht) hcartan⟩

/-- **The spherical Hecke algebras of a quasi-split group are commutative at almost all places**,
with coefficients in any commutative semiring, if `G(K_v) = M(𝒪_v) T(K_v) M(𝒪_v)` for almost all
`v`. -/
theorem eventually_isMulCommutative_heckeFunctionAlgebra_level (A : Type*) [CommSemiring A] :
    ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) := by
  obtain ⟨θ, -, h⟩ := hB.exists_iso_eventually_exists_mapDomain_inv_eq_mul_mul hH hBI hT D M
    hcartan
  exact h.mono fun v hv ↦ ⟨⟨Subgroup.HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset
    (BialgEquiv.mapDomainMulEquiv (_root_.CommHopfAlgCat.ofIso θ)) fun g ↦ by
      simpa only [BialgEquiv.mapDomainMulEquiv_apply, CommHopfAlgCat.coe_ofIso] using hv g⟩⟩

/-- **Gelfand pairs at almost all places.** For a quasi-split group `G` with a model `M` such that
`G(K_v) = M(𝒪_v) T(K_v) M(𝒪_v)` for almost all `v`, the pair `(G(K_v), M(𝒪_v))` is a Gelfand pair
for every Haar measure, for almost all `v`. -/
theorem eventually_isGelfandPair_level :
    ∀ᶠ v in cofinite, ∀ [MeasurableSpace (LocalPoints R K H v)] [BorelSpace (LocalPoints R K H v)]
      (μ : Measure (LocalPoints R K H v)) [μ.IsHaarMeasure], μ.IsGelfandPair (M.level v) := by
  obtain ⟨θ, hθ, h⟩ := hB.exists_iso_eventually_exists_mapDomain_inv_eq_mul_mul hH hBI hT D M
    hcartan
  have hθθ : θ.hom.hom.comp θ.hom.hom = BialgHom.id K H := by
    have hc : θ.hom ≫ θ.hom = 𝟙 H := by
      nth_rw 1 [← hθ]
      rw [Iso.symm_hom, θ.inv_hom_id]
    rw [← _root_.CommHopfAlgCat.hom_comp, hc, CommHopfAlgCat.hom_id_eq_bialgHom_id]
  refine h.mono fun v hv _ _ μ _ ↦ Measure.isGelfandPair_of_antiAut μ _
    (σ := fun g ↦ BialgHom.mapDomain θ.hom.hom g⁻¹) ?_
    (fun x y ↦ by simp only [mul_inv_rev, map_mul]) (fun x ↦ ?_) hv
  · exact (BialgHom.continuous_mapDomain _).comp continuous_inv
  · simp only [map_inv, inv_inv]
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hθθ, BialgHom.mapDomain_id,
      MonoidHom.id_apply]

/-- **The spherical line at almost all places.** Let `G` be a quasi-split group with a model `M`
such that `G(K_v) = M(𝒪_v) T(K_v) M(𝒪_v)` for almost all `v`, and let the rings `𝒪_v` be compact.
Then for almost all `v` the `M(𝒪_v)`-invariants of every irreducible admissible representation of
`G(K_v)` over an algebraically closed field of characteristic zero have dimension at most one.

Admissibility is not a hypothesis. The invariants are finite-dimensional if the representation is
admissible; if they were infinite-dimensional, `Module.finrank` would be `0` and the bound would say
nothing. -/
theorem eventually_finrank_invariants_level_le_one
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    ∀ᶠ v in cofinite, ∀ {V : Type w} [AddCommGroup V] [Module k V]
      (ρ : Representation k (LocalPoints R K H v) V) [ρ.IsIrreducible],
      Module.finrank k (invariants (ρ.comp (M.level v).subtype)) ≤ 1 := by
  refine (hB.eventually_isMulCommutative_heckeFunctionAlgebra_level hH hBI hT D M hcartan k).mono
    fun v hcomm V _ _ ρ hρ ↦ ?_
  by_cases hv : v ∈ S
  -- At a place of `S` the level is the whole group, so an invariant vector spans `V`.
  · rcases eq_or_ne (invariants (ρ.comp (M.level v).subtype)) ⊥ with h | h
    · exact (congrArg (fun W : Submodule k V ↦ Module.finrank k W) h).trans_le (by simp)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
    have h1 := hρ.finrank_eq_one_of_invariants_ne_bot <| (Submodule.ne_bot_iff _).mpr
      ⟨x, fun g ↦ hx ⟨g, M.level_of_mem hv ▸ Subgroup.mem_top g⟩, hx0⟩
    have := Module.finite_of_finrank_eq_succ h1
    exact (Submodule.finrank_le _).trans h1.le
  have hc := M.isCompact_level v hv
  have := isCompact_iff_compactSpace.mp hc
  have := IsHeckeTriple.top_of_isCompact_of_isOpen hc (M.isOpen_level v)
  have : IsMulCommutative (HeckeAlgebraLevel (LocalPoints R K H v) (M.level v) k) :=
    (Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv _ k).toMulEquiv.isMulCommutative.1 hcomm
  exact HeckeAlgebraLevel.finrank_invariants_le_one (M.isOpen_level v)
    (hasUnitProOrder_of_algebra ℚ)

end

end TauCeti.HopfIdeal.IsBorel
