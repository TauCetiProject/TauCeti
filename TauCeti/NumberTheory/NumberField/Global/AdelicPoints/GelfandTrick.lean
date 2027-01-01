/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.ChevalleyInvolution
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut

/-!
# Gelfand's trick at almost all finite places

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, and let `M` be an integral model of an affine group `G` of finite type over `K`. An
automorphism `θ` of `G` over `K` need not preserve `M`, but it preserves the integral points
`K_v = M(𝒪_v)` at almost all finite places `v`. If every double coset `K_v g K_v` contains an
element inverted by `θ`, then `θ(g)⁻¹` belongs to `K_v g K_v` for every `g`, and the algebra of
Hecke functions of `(G(K_v), K_v)` is commutative by Gelfand's trick. So one automorphism over `K`
treats almost all places at once.

This applies to the Chevalley involution of a pinned reductive group. It inverts the maximal torus
`T`, so the algebra is commutative at almost all places where the Cartan decomposition
`G(K_v) = K_v T(K_v) K_v` holds.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.eventually_isMulCommutative_heckeFunctionAlgebra`: the Hecke
  algebras are commutative at almost all places if `θ` inverts representatives of the double cosets.
* `TauCeti.Pinning.IsChevalleyInvolution.eventually_isMulCommutative_heckeFunctionAlgebra`: for a
  pinned group with a Chevalley involution, this follows from the Cartan decomposition at almost all
  places.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* B. H. Gross, *On the Satake isomorphism*, in *Galois representations in arithmetic algebraic
  geometry*, London Math. Soc. Lecture Note Ser. 254 (1998), 223–237, §2.
-/

public section

open CategoryTheory DoubleCoset Filter IsDedekindDomain
open TauCeti.AdelicPoints TauCeti.IntegralModel

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)}

/-- **Gelfand's trick at almost all places.** Let `M` be an integral model of `G = Spec H` and `θ`
an automorphism of `G`. If at almost all places `v` every double coset of `M.level v` in `G(K_v)`
contains an element inverted by `θ`, then the algebra of Hecke functions of `(G(K_v), M.level v)` is
commutative at almost all places. -/
theorem IntegralModel.SIntegerModel.eventually_isMulCommutative_heckeFunctionAlgebra {H : Type u}
    [CommRing H] [HopfAlgebra K H] (M : SIntegerModel R K H S) (θ : H ≃ₐc[K] H) (A : Type*)
    [CommSemiring A]
    (h : ∀ᶠ v in cofinite, ∀ g : LocalPoints R K H v,
      ∃ t, BialgHom.mapDomain θ.toBialgHom t = t⁻¹ ∧
        g ∈ doubleCoset t (M.level v : Set (LocalPoints R K H v)) (M.level v)) :
    ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) := by
  filter_upwards [h, M.eventually_level_le_comap M (by simp) θ.toBialgHom] with v hv hle
  exact Subgroup.HeckeFunctionAlgebra.isMulCommutative_of_forall_exists_map_eq_inv A
    (BialgEquiv.mapDomainMulEquiv θ) (fun _ hk ↦ by simpa using hle hk) (by simpa using hv)

/-- **Commutative Hecke algebras from the Chevalley involution.** Let `G = Spec H` be a pinned
reductive group over `K` with split maximal torus `T` and a Chevalley involution, and let `M` be an
integral model of `G`. If the Cartan decomposition `G(K_v) = M.level v * T(K_v) * M.level v` holds
at almost all places `v`, then the algebra of Hecke functions of `(G(K_v), M.level v)` is
commutative at almost all places. -/
theorem Pinning.IsChevalleyInvolution.eventually_isMulCommutative_heckeFunctionAlgebra
    {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H] [Algebra.Smooth K H] {r : ℕ}
    {P : Pinning K H r} {θ : H ≅ H} (hθ : P.IsChevalleyInvolution θ) (M : SIntegerModel R K H S)
    (A : Type*) [CommSemiring A]
    (h : ∀ᶠ v in cofinite, ∀ g : LocalPoints R K H v,
      ∃ t : WithConv (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[K]
          v.adicCompletion K),
        g ∈ doubleCoset (BialgHom.mapDomain P.torus.coordinateMap.hom t)
          (M.level v : Set (LocalPoints R K H v)) (M.level v)) :
    ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra A) := by
  refine M.eventually_isMulCommutative_heckeFunctionAlgebra (CommHopfAlgCat.ofIso θ) A
    (h.mono fun v hv g ↦ ?_)
  obtain ⟨t, ht⟩ := hv g
  exact ⟨_, hθ.mapDomain_torus t, ht⟩

end TauCeti
