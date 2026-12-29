/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.RingTheory.Henselian.Strict
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.StableLattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.RepresentationTheory.Subrepresentation.Core
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra
import TauCeti.RingTheory.Smooth.StrictHenselianPoint

/-!
# Stable lattices in representations of the generic fiber

Let `𝒢 = Spec A` be an affine group scheme over a domain `O` with fraction field `K`, and let `V` be
a representation of its generic fiber, that is, a comodule over `K ⊗[O] A`. This file relates two
conditions on an `O`-submodule `Λ` of `V`: that `Λ` is a representation of `𝒢`, which means that it
is a subcomodule over `A`, and that `Λ` is preserved by the integral points of `𝒢`.

* If `O` is noetherian and `V` is finite-dimensional, then `V` has an `O`-lattice that is preserved
  by the group `𝒢(O)`, because `𝒢(O)` acts through a bounded group of automorphisms of `V`.
* Let `O` be a discrete valuation ring and `𝒢` smooth. Let `B` be a strictly henselian local
  `O`-subalgebra of a commutative `K`-algebra `L`, with `O → B` local. An `O`-submodule `Λ` that
  spans `V` over `K` is a representation of `𝒢` exactly when `𝒢(B)` preserves the `B`-span of `Λ` in
  `L ⊗[K] V`. If `O` is itself strictly henselian, this is the condition that `𝒢(O)` preserves `Λ`.

So the representations of `𝒢` on lattices in `V` are the lattices preserved by a group of points.
This is a linear form of the extension principle of Bruhat and Tits
(`TauCeti.IntegralModel.SmoothModel.existsUnique_extend_iff`).

The condition that `Λ` spans `V` cannot be omitted: remove from the constant group `ℤ/2` over `O`
the closed point of the component that does not contain the identity. The result is a smooth affine
group scheme whose only point with values in `B` is the identity, so its points with values in `B`
preserve every `K`-subspace of `V`, although not every subspace is a subrepresentation.

## Main results

* `TauCeti.IntegralModel.exists_isFullLattice_mapsTo_basePointsRepresentation`: the existence of
  lattices preserved by the integral points.
* `TauCeti.IntegralModel.exists_subcomodule_eq_iff_forall_mapsTo_endOfPoint`: the criterion with
  points in a strictly henselian extension of `O`.
* `TauCeti.IntegralModel.exists_subcomodule_eq_iff_forall_mapsTo_basePointsRepresentation`: the
  criterion with integral points, for a strictly henselian `O`.
* `TauCeti.IntegralModel.mapsTo_basePointsRepresentation_of_mem_integralPoints`: integral points
  preserve every subcomodule over `A`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.7.1–1.7.6, pp. 37–39.
* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Theorem VI.11.1, where stable
  lattices are used to compare models of a reductive group.
-/

public section

open TensorProduct

namespace TauCeti.IntegralModel

section PointsIn

variable {O K L A V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] [CommRing L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
  [CommRing A] [Algebra O A] [Coalgebra O A]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [Comodule K (K ⊗[O] A) V]

/-- Let `y` be the point of the generic fiber given by a point `x : A → B`. If `y` sends `1 ⊗ m`
into the `B`-span of `Λ`, then applying `x` to the coefficients of the coaction of `m` gives an
element of `Λ ⊗[O] B`. -/
private theorem lTensor_restrictScalarsCoact_mem_range {Λ : Submodule O V} {B : Subalgebra O L}
    {x : A →ₐ[O] B} {y : K ⊗[O] A →ₐ[K] L} (hy : ∀ a : A, y (1 ⊗ₜ[O] a) = x a) {m : V}
    (hm : Comodule.endOfPoint V y (1 ⊗ₜ[K] m) ∈
      Submodule.span B (TensorProduct.mk K L V 1 '' Λ)) :
    x.toLinearMap.lTensor V (Comodule.restrictScalarsCoact (R := O) (A := K) (C := A) m) ∈
      LinearMap.range (Λ.subtype.rTensor B) := by
  have : Module.IsTorsionFree O V := .trans_faithfulSMul O K V
  -- Compare in `V ⊗[O] L`, using the identification of `V ⊗[K] L` with `V ⊗[O] L`.
  have := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors O) K V L
  let θ : L ⊗[K] V →ₗ[O] V ⊗[O] L := TensorProduct.mapOfCompatibleSMul O K O V L ∘ₗ
    (TensorProduct.comm K L V).toLinearMap.restrictScalars O
  have hθ : θ (Comodule.endOfPoint V y (1 ⊗ₜ[K] m)) = B.val.toLinearMap.lTensor V
      (x.toLinearMap.lTensor V (Comodule.restrictScalarsCoact (R := O) (A := K) (C := A) m)) := by
    have hz := Comodule.restrictScalarsCoact_apply (R := O) (A := K) (C := A) m
    rw [← LinearEquiv.symm_apply_eq] at hz
    rw [Comodule.endOfPoint_tmul, one_smul, ← hz]
    induction Comodule.restrictScalarsCoact (R := O) (A := K) (C := A) m with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul v a => simp [θ, hy]
  -- The `B`-span of `Λ` is the image of `B ⊗[O] Λ`.
  have hrange : TensorProduct.mk K L V 1 '' Λ =
      LinearMap.range ((TensorProduct.mk K L V 1).restrictScalars O ∘ₗ Λ.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_coe,
      LinearMap.coe_restrictScalars]
  rw [hrange, ← LinearMap.range_liftBaseChange] at hm
  obtain ⟨u, hu⟩ := hm
  refine ⟨TensorProduct.comm O B Λ u, Module.Flat.lTensor_preserves_injective_linearMap (M := V)
    B.val.toLinearMap Subtype.val_injective (Eq.trans ?_ hθ)⟩
  rw [← hu]
  clear hu
  induction u with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b n => simp [θ, Subalgebra.smul_def, TensorProduct.smul_tmul']

/-- **Representations of a smooth group scheme on lattices are detected by strictly henselian
points.** Let `𝒢 = Spec A` be a smooth affine group scheme over a discrete valuation ring `O` with
fraction field `K`, and `V` a representation of its generic fiber. Let `B` be a strictly henselian
local `O`-subalgebra of a commutative `K`-algebra `L` with `O → B` local. An `O`-submodule `Λ` that
spans `V` over `K` is a subcomodule over `A` exactly when every point of `𝒢` with values in `B`
preserves the `B`-span of `Λ` in `L ⊗[K] V`. The group structure of `𝒢` plays no role, so `A` can be
any smooth algebra with a coalgebra structure. -/
theorem exists_subcomodule_eq_iff_forall_mapsTo_endOfPoint [Algebra.Smooth O A]
    {Λ : Submodule O V} (hΛ : Submodule.span K (Λ : Set V) = ⊤) (B : Subalgebra O L)
    [IsStrictlyHenselianLocalRing B] [IsLocalHom (algebraMap O B)] :
    letI := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
    (∃ N : Subcomodule O A V, N.toSubmodule = Λ) ↔
      ∀ y : K ⊗[O] A →ₐ[K] L, (∀ a : A, y (1 ⊗ₜ[O] a) ∈ B) →
        Set.MapsTo (Comodule.endOfPoint V y) (Submodule.span B (TensorProduct.mk K L V 1 '' Λ))
          (Submodule.span B (TensorProduct.mk K L V 1 '' Λ)) := by
  let := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
  refine ⟨?_, fun h ↦ ⟨.ofSubmodule Λ fun m hm ↦ ?_, rfl⟩⟩
  · rintro ⟨N, rfl⟩ y hy
    exact N.mapsTo_endOfPoint_span_image B hy
  have : Module.IsTorsionFree O L := .trans_faithfulSMul O K L
  have htors : Module.IsTorsion O (V ⧸ Λ) := (Submodule.isTorsion'_quotient_iff _ _).mpr
    ((Submodule.span_eq_top_iff_forall_exists_smul_mem (nonZeroDivisors O)).mp hΛ)
  -- It is enough to apply the points `x : A → B` to the coefficients of the coaction of `m`.
  rw [Comodule.restrictScalars_coact, ← LinearMap.rTensor_def,
    IsStrictlyHenselianLocalRing.mem_range_rTensor_subtype_iff_forall_algHom B htors]
  intro x
  let y : K ⊗[O] A →ₐ[K] L :=
    Algebra.TensorProduct.lift (Algebra.ofId K L) (B.val.comp x) fun _ _ ↦ .all _ _
  have hy (a : A) : y (1 ⊗ₜ[O] a) = x a := by simp [y]
  exact lTensor_restrictScalarsCoact_mem_range hy <|
    h y (fun a ↦ hy a ▸ (x a).property) (Submodule.subset_span ⟨m, hm, rfl⟩)

end PointsIn

section IntegralPoints

section Semiring

variable {O K A V : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [HopfAlgebra O A] [AddCommMonoid V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- Under `K ⊗[K] V ≃ V`, the span of `Λ` over the image of `O` in `K` is `Λ`. -/
private theorem mem_span_bot_image_mk_iff {Λ : Submodule O V} {x : K ⊗[K] V} :
    x ∈ Submodule.span (⊥ : Subalgebra O K) (TensorProduct.mk K K V 1 '' Λ) ↔
      TensorProduct.lid K V x ∈ Λ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.subset_span ⟨_, hx, ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      simpa using hm
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx =>
      obtain ⟨s, hs⟩ := Algebra.mem_bot.mp r.property
      rw [Subalgebra.smul_def, ← hs, map_smul, algebraMap_smul]
      exact Λ.smul_mem s hx
  · exact (TensorProduct.lid K V).symm_apply_apply x

variable [Comodule K (K ⊗[O] A) V]

/-- **Integral points preserve subcomodules.** Let `𝒢 = Spec A` be an affine group scheme over `O`,
and `V` a representation of its base change to `K`. The integral points of `𝒢` preserve every
`O`-submodule of `V` that is a subcomodule over `A`. -/
theorem mapsTo_basePointsRepresentation_of_mem_integralPoints {g : WithConv (K ⊗[O] A →ₐ[K] K)}
    (hg : g ∈ integralPoints O K A) :
    letI := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
    ∀ N : Subcomodule O A V, Set.MapsTo (Comodule.basePointsRepresentation V g) N N := by
  let := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
  intro N m hm
  obtain ⟨x, rfl⟩ := mem_integralPoints_iff_exists.mp hg
  rw [Comodule.basePointsRepresentation_apply]
  exact mem_span_bot_image_mk_iff.mp <| N.mapsTo_endOfPoint_span_image ⊥
    (fun a ↦ Algebra.mem_bot.mpr ⟨x a, by simp⟩) (Submodule.subset_span ⟨m, hm, rfl⟩)

end Semiring

variable {O K A V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V]
  [Module O V] [IsScalarTower O K V]

variable (K A) in
/-- The integral points send a finitely generated `O`-submodule into a finitely generated one: they
are bounded in every representation. For generators `m` of `P` with coactions `∑ wᵢ ⊗ aᵢ`, the
translate of `m` by an integral point `x` is `∑ x(aᵢ) wᵢ`. -/
private theorem exists_fg_forall_basePointsRepresentation_mem [Semiring A] [HopfAlgebra O A]
    [Comodule K (K ⊗[O] A) V] {P : Submodule O V} (hP : P.FG) :
    ∃ W : Submodule O V, W.FG ∧ ∀ g ∈ integralPoints O K A, ∀ m ∈ P,
      Comodule.basePointsRepresentation V g m ∈ W := by
  obtain ⟨s, hs⟩ := hP
  obtain ⟨W, hW, hsW⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    (Comodule.restrictScalarsCoact (R := O) (A := K) (C := A) '' (s : Set V))
    (s.finite_toSet.image _)
  refine ⟨W, Module.Finite.iff_fg.mp hW, fun g hg ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mem_integralPoints_iff_exists.mp hg
  suffices h : P ≤ W.comap ((Comodule.basePointsRepresentation V
      (AlgHom.pointsBaseChange (k := O) (A := A) K x)).restrictScalars O) from h
  rw [← hs, Submodule.span_le]
  intro m hm
  obtain ⟨t, ht⟩ := hsW ⟨m, hm, rfl⟩
  rw [Comodule.restrictScalarsCoact_apply, ← LinearEquiv.symm_apply_eq] at ht
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
    Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul, one_smul, ← ht]
  clear ht
  induction t with
  | add s t hs ht => simpa only [map_add] using add_mem hs ht
  | tmul w a => simpa using W.smul_mem (x a) w.property

variable (A) in
/-- **Integral points preserve a lattice.** Let `𝒢 = Spec A` be an affine group scheme over a
noetherian domain `O` with fraction field `K`, and `V` a finite-dimensional representation of its
generic fiber. Every finitely generated `O`-submodule `P` of `V` is contained in a full `O`-lattice
of `V` that is preserved by the group `𝒢(O)` of integral points. If `𝒢` is flat, the lattice can be
chosen to be a subcomodule over `A` (`TauCeti.Subcomodule.exists_le_isFullLattice`), which is
stronger by `mapsTo_basePointsRepresentation_of_mem_integralPoints`. -/
theorem exists_isFullLattice_mapsTo_basePointsRepresentation [IsNoetherianRing O]
    [IsFractionRing O K] [Semiring A] [HopfAlgebra O A] [Comodule K (K ⊗[O] A) V]
    [Module.Finite K V] {P : Submodule O V} (hP : P.FG) :
    ∃ Λ : Submodule O V, P ≤ Λ ∧ Λ.IsFullLattice K ∧
      ∀ g ∈ integralPoints O K A, Set.MapsTo (Comodule.basePointsRepresentation V g) Λ Λ := by
  -- Enlarge `P` to a full lattice `P'`.
  let P' : Submodule O V := P ⊔ Submodule.span O (Set.range (Module.finBasis K V))
  have hP' : P'.FG := hP.sup (Submodule.fg_span (Set.finite_range _))
  have : P'.IsFullLattice K := .of_le_of_fg K le_sup_right hP'
  obtain ⟨W, hW, h⟩ := exists_fg_forall_basePointsRepresentation_mem K A hP'
  -- Take the largest submodule of `W` that is preserved by the integral points.
  let ρ : Representation O (integralPoints O K A) V := Representation.restrictScalars O
    ((Comodule.basePointsRepresentation V).comp (integralPoints O K A).subtype)
  have hρ (g : integralPoints O K A) (m : V) :
      ρ g m = Comodule.basePointsRepresentation V g.val m := by
    simp [ρ, Representation.restrictScalars_apply]
  let Λ := Subrepresentation.core ρ W
  have hPΛ : P' ≤ Λ.toSubmodule := fun m hm ↦
    Subrepresentation.mem_core.mpr fun g ↦ hρ g m ▸ h g g.property m hm
  have := isNoetherian_of_fg_of_noetherian W hW
  exact ⟨Λ.toSubmodule, le_sup_left.trans hPΛ, .of_le_of_fg K hPΛ
    (.of_le_of_isNoetherian Subrepresentation.toSubmodule_core_le),
    fun g hg m hm ↦ hρ ⟨g, hg⟩ m ▸ Λ.apply_mem_toSubmodule ⟨g, hg⟩ hm⟩

/-- **Representations of a smooth group scheme on lattices are detected by integral points over a
strictly henselian base.** Let `𝒢 = Spec A` be a smooth affine group scheme over a strictly
henselian discrete valuation ring `O` with fraction field `K`, and `V` a representation of its
generic fiber. An `O`-submodule `Λ` that spans `V` over `K` is a subcomodule over `A` exactly when
it is preserved by the group `𝒢(O)` of integral points. -/
theorem exists_subcomodule_eq_iff_forall_mapsTo_basePointsRepresentation [IsDomain O]
    [IsDiscreteValuationRing O] [IsStrictlyHenselianLocalRing O] [IsFractionRing O K] [CommRing A]
    [HopfAlgebra O A] [Algebra.Smooth O A] [Comodule K (K ⊗[O] A) V] {Λ : Submodule O V}
    (hΛ : Submodule.span K (Λ : Set V) = ⊤) :
    letI := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
    (∃ N : Subcomodule O A V, N.toSubmodule = Λ) ↔
      ∀ g ∈ integralPoints O K A, Set.MapsTo (Comodule.basePointsRepresentation V g) Λ Λ := by
  let := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := V)
  refine ⟨?_, fun h ↦ (exists_subcomodule_eq_iff_forall_mapsTo_endOfPoint hΛ
    (⊥ : Subalgebra O K)).mpr fun y hy x hx ↦ ?_⟩
  · rintro ⟨N, rfl⟩ g hg
    exact mapsTo_basePointsRepresentation_of_mem_integralPoints hg N
  · have hy' : WithConv.toConv y ∈ integralPoints O K A :=
      (mem_integralPoints_iff A _).mpr fun a ↦ by simpa [Algebra.mem_bot] using hy a
    rw [SetLike.mem_coe, mem_span_bot_image_mk_iff] at hx ⊢
    rw [← WithConv.ofConv_toConv y, Comodule.lid_endOfPoint]
    exact h _ hy' hx

end IntegralPoints

end TauCeti.IntegralModel
