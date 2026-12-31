/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Projection
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.RepresentationTheory.FreeOfBasis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# Weights of representations of an extension of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `N = D(G)` with
character group `G`, over a commutative semiring `R`. The restriction to `N` of a representation of
`L` is graded by `G`, and `γ` maps the part of weight `g` to the part of weight `γ • g`. The weight
spaces are those of `TauCeti.DiagonalizableGroup.weightSpace`.

The building blocks are the representations with a basis `b (i, γ)`, for `i` in a set `ι` and `γ` in
`Γ`, such that `δ • b (i, γ) = b (i, δ * γ)` and `b (i, 1)` has a given weight `wt i`. A morphism
from such a representation to `V` is a choice of a vector of weight `wt i` in `V` for each `i`. In
the opposite direction, sums over `Γ` give morphisms into every `V` from each representation
in which the `Γ`-orbit of some vector `v` of weight `wt i` is split off freely: there is a linear
functional which is `1` on `v` and `0` on `γ • v` for `γ ≠ 1`. These are sums of conjugates of a
linear map, without a division by the order of `Γ`.

## Main definitions

* `TauCeti.ConstantGroup.IsFreeOrbitBasis`: a basis as above.
* `TauCeti.ConstantGroup.HasSplitOrbitWeight`: the orbit of some vector of weight `g` is split off
  freely.
* `TauCeti.ConstantGroup.IsSplitExtension.orbitHom` and
  `TauCeti.ConstantGroup.IsSplitExtension.sumConjHom`: the two kinds of morphisms.
* `TauCeti.ConstantGroup.IsSplitExtension.orbitComodule`: the representation with a basis as above,
  for each family `wt` of weights.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.sumConjHom_apply_of_dual`: the sum of conjugates sends `v`
  to the chosen vector.
* `TauCeti.ConstantGroup.IsSplitExtension.coact_convolutionAction_weightSum`: the projection onto
  the weights in a finite `Γ`-stable set commutes with `L`.
* `TauCeti.ConstantGroup.IsSplitExtension.fg_range_convolutionAction_weightSum`: the functions on
  `L` which have only weights in a finite set form a finitely generated module.
* `TauCeti.ConstantGroup.HasSplitOrbitWeight.tensor`: tensoring with a representation of which the
  weight `g'` splits off multiplies the weight of a free orbit by `g'`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 (diagonalizable groups) and I.3
  (induction).
-/

public section

open TensorProduct WithConv TauCeti.Comodule

namespace TauCeti

namespace ConstantGroup

section FreeOrbit

variable {R C G Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [Monoid G] [Monoid Γ]
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N]

/-- The basis `b` of `M` is permuted freely by `Γ`, which acts by multiplication on the second
index, and `b (i, 1)` has weight `wt i`. -/
structure IsFreeOrbitBasis (f : C →ₐc[R] MonoidAlgebra R G) (s : Γ →* WithConv (C →ₐ[R] R))
    {ι : Type*} (b : Module.Basis (ι × Γ) R M) (wt : ι → G) : Prop where
  /-- The vector `b (i, 1)` has weight `wt i`. -/
  mem (i : ι) : b (i, 1) ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom (wt i)
  /-- The action of `Γ` permutes the basis. -/
  smul (γ : Γ) (i : ι) (δ : Γ) : basePointsRepresentation (H := C) M (s γ) (b (i, δ)) = b (i, γ * δ)

/-- The `Γ`-orbit of some vector `v` of weight `g` is split off `M` freely: some linear functional
takes the value `1` at `v` and vanishes at `γ • v` for `γ ≠ 1`. -/
def HasSplitOrbitWeight (f : C →ₐc[R] MonoidAlgebra R G) (s : Γ →* WithConv (C →ₐ[R] R))
    (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M] (g : G) : Prop :=
  ∃ v ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom g, ∃ φ : Module.Dual R M, φ v = 1 ∧
    ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0

variable {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}

/-- Unfolding `HasSplitOrbitWeight`. -/
theorem hasSplitOrbitWeight_iff {g : G} : HasSplitOrbitWeight f s M g ↔
    ∃ v ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom g, ∃ φ : Module.Dual R M, φ v = 1 ∧
      ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0 :=
  Iff.rfl

/-- If the orbit of a vector of weight `g` is split off freely, then the weight `g` splits off. -/
theorem HasSplitOrbitWeight.hasSplitWeight {g : G} (h : HasSplitOrbitWeight f s M g) :
    letI : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
    HasSplitWeight R G M g := by
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  obtain ⟨v, hv, φ, hφ, _⟩ := h
  rw [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at hv
  exact hasSplitWeight_iff.mpr ⟨v, hv, φ, hφ⟩

/-- The orbits of a free orbit basis are split off freely. -/
theorem IsFreeOrbitBasis.hasSplitOrbitWeight {ι : Type*} {b : Module.Basis (ι × Γ) R M}
    {wt : ι → G} (hb : IsFreeOrbitBasis f s b wt) (i : ι) : HasSplitOrbitWeight f s M (wt i) :=
  ⟨b (i, 1), hb.mem i, b.coord (i, 1), by simp, fun γ hγ ↦ by
    rw [hb.smul, mul_one, b.coord_apply, b.repr_self,
      Finsupp.single_eq_of_ne (by simpa using hγ.symm)]⟩

/-- A morphism is determined by the images of the vectors `b (i, 1)`. -/
theorem IsFreeOrbitBasis.hom_ext {ι : Type*} {b : Module.Basis (ι × Γ) R M} {wt : ι → G}
    (hb : IsFreeOrbitBasis f s b wt) {φ ψ : Comodule.Hom R C M N}
    (hφ : ∀ i, φ (b (i, 1)) = ψ (b (i, 1))) : φ = ψ := by
  refine Comodule.Hom.ext <| LinearMap.congr_fun (f := φ.toLinearMap) (g := ψ.toLinearMap) <|
    b.ext fun p ↦ ?_
  have hp : b p = basePointsRepresentation (H := C) M (s p.2) (b (p.1, 1)) := by
    rw [hb.smul, mul_one]
  rw [hp]
  exact (φ.map_basePointsRepresentation _ _).trans <|
    congr(basePointsRepresentation (H := C) N (s p.2) $(hφ p.1)).trans
      (ψ.map_basePointsRepresentation _ _).symm

section Tensor

attribute [local instance] Comodule.tensor

/-- If the orbit of a vector of weight `g` is split off `M` freely and the weight `g'` splits off
`N`, then the orbit of a vector of weight `g * g'` is split off `M ⊗ N` freely. -/
theorem HasSplitOrbitWeight.tensor {g g' : G} (hM : HasSplitOrbitWeight f s M g)
    (hN : letI : Comodule R (MonoidAlgebra R G) N := Corestrict f.toCoalgHom
      HasSplitWeight R G N g') :
    HasSplitOrbitWeight f s (M ⊗[R] N) (g * g') := by
  obtain ⟨v, hv, φ, hφ, hφ'⟩ := hM
  let : Comodule R (MonoidAlgebra R G) N := Corestrict f.toCoalgHom
  obtain ⟨w, hw, ψ, hψ⟩ := hasSplitWeight_iff.mp hN
  rw [← DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at hw
  exact ⟨v ⊗ₜ w, DiagonalizableGroup.tmul_mem_weightSpace_tensor f hv hw,
    LinearMap.mul' R R ∘ₗ map φ ψ, by simp [hφ, hψ], fun γ hγ ↦ by
      simp [basePointsRepresentation_tensor_tmul, hφ' γ hγ]⟩

end Tensor

end FreeOrbit

namespace IsSplitExtension

section FreeOrbit

variable {R C G Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommMonoid G]
  [Monoid Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N]

include h

/-- The element `γ` sends vectors of weight `g` to vectors of weight `γ • g`. -/
theorem basePointsRepresentation_mem_weightSpace (γ : Γ) {g : G} {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom g) :
    basePointsRepresentation (H := C) M (s γ) m ∈
      DiagonalizableGroup.weightSpace M f.toCoalgHom (γ • g) := by
  rw [DiagonalizableGroup.mem_weightSpace, ← corestrictCoact_apply] at hm ⊢
  rw [h.corestrictCoact_basePointsRepresentation, hm, map_tmul, Representation.ofMulAction_single]

/-- On the coset of `γ`, a function of weight `g` on `L` is a multiple of the character `γ • g`. -/
private theorem exists_restrictMulRight_eq_single {g : G} {x : C}
    (hx : x ∈ DiagonalizableGroup.weightSpace C f.toCoalgHom g) (γ : Γ) :
    ∃ r : R, f.restrictMulRight (s γ) x = MonoidAlgebra.single (γ • g) r := by
  have hγ := DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace f.toCoalgHom
    (h.basePointsRepresentation_mem_weightSpace γ hx)
  rw [basePointsRepresentation_regular, MonoidAlgebra.smul_single'] at hγ
  exact ⟨_, (f.restrictMulRight_apply (s γ) x).trans hγ⟩

/-- The functions on `L` which have only weights in the finite set `T` form a finitely generated
module. This module is the image of the projection `f.toCoalgHom.weightSum T` on functions. -/
theorem fg_range_convolutionAction_weightSum [Finite Γ] (T : Finset G) :
    (LinearMap.range (convolutionAction (M := C) (f.toCoalgHom.weightSum T))).FG := by
  classical
  let := Fintype.ofFinite Γ
  let P : Module.End R C := convolutionAction (f.toCoalgHom.weightSum T)
  have hP : IsIdempotentElem P := (f.toCoalgHom.isIdempotentElem_weightSum T).map convolutionAction
  -- The function which is the character `γ • g` on the coset of `γ`, and `0` elsewhere.
  let b (p : Γ × T) : C :=
    h.isRightTransversal.algEquiv.symm (Pi.single p.1 (MonoidAlgebra.single (p.1 • p.2.val) 1))
  have hb : LinearMap.range P ≤ Submodule.span R (Set.range b) := by
    rw [CoalgHom.range_convolutionAction_weightSum]
    refine iSup₂_le fun g hg x hx ↦ ?_
    choose r hr using h.exists_restrictMulRight_eq_single hx
    have hxb : x = ∑ γ : Γ, r γ • b (γ, ⟨g, hg⟩) := by
      refine h.isRightTransversal.algEquiv.injective (funext fun γ ↦ ?_)
      rw [h.isRightTransversal.algEquiv_apply, hr]
      simp [b, Pi.single_apply]
    rw [hxb]
    exact Submodule.sum_mem _ fun γ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hPb : LinearMap.range P = (Submodule.span R (Set.range b)).map P := by
    refine le_antisymm ?_ LinearMap.map_le_range
    rintro - ⟨x, rfl⟩
    exact ⟨P x, hb ⟨x, rfl⟩, LinearMap.congr_fun hP x⟩
  exact hPb ▸ (Submodule.fg_span (Set.finite_range b)).map P

section Orbit

variable {ι : Type*} {b : Module.Basis (ι × Γ) R M} {wt : ι → G}

/-- The vector `b (i, γ)` of a free orbit basis has weight `γ • wt i`. -/
theorem basis_mem_weightSpace (hb : IsFreeOrbitBasis f s b wt) (p : ι × Γ) :
    b p ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom (p.2 • wt p.1) := by
  have := h.basePointsRepresentation_mem_weightSpace p.2 (hb.mem p.1)
  rwa [hb.smul, mul_one] at this

/-- **Morphisms out of a representation with a free orbit basis.** Vectors `u i` of weight `wt i` in
`N` give a morphism with `b (i, γ) ↦ γ • u i`. -/
noncomputable def orbitHom [Finite Γ] (hb : IsFreeOrbitBasis f s b wt) (u : ι → N)
    (hu : ∀ i, u i ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom (wt i)) :
    Comodule.Hom R C M N :=
  h.homOfCommute (b.constr R fun p ↦ basePointsRepresentation (H := C) N (s p.2) (u p.1))
    (b.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, b.constr_basis, corestrictCoact_apply,
        corestrictCoact_apply,
        DiagonalizableGroup.mem_weightSpace.mp (h.basis_mem_weightSpace hb p),
        DiagonalizableGroup.mem_weightSpace.mp
          (h.basePointsRepresentation_mem_weightSpace _ (hu _)),
        LinearMap.rTensor_tmul, b.constr_basis])
    (fun γ ↦ b.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, b.constr_basis, hb.smul, b.constr_basis,
        map_mul, map_mul, mul_apply_eq_comp])

/-- The morphism `orbitHom` sends `b (i, γ)` to `γ • u i`. -/
@[simp]
theorem orbitHom_basis [Finite Γ] (hb : IsFreeOrbitBasis f s b wt) (u : ι → N)
    (hu : ∀ i, u i ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom (wt i)) (p : ι × Γ) :
    h.orbitHom hb u hu (b p) = basePointsRepresentation (H := C) N (s p.2) (u p.1) := by
  rw [orbitHom, homOfCommute_apply, b.constr_basis]

end Orbit

end FreeOrbit

section SumConj

variable {R C G Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommMonoid G]
  [Group Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N]

include h

/-- The weights of a representation of `L` are stable under `Γ`. -/
theorem weightSpace_smul_ne_bot (γ : Γ) {g : G}
    (hg : DiagonalizableGroup.weightSpace M f.toCoalgHom g ≠ ⊥) :
    DiagonalizableGroup.weightSpace M f.toCoalgHom (γ • g) ≠ ⊥ := by
  obtain ⟨m, hm, hm₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
  refine Submodule.ne_bot_iff _ |>.mpr
    ⟨_, h.basePointsRepresentation_mem_weightSpace γ hm, fun h₀ ↦ hm₀ ?_⟩
  exact (Representation.apply_bijective (basePointsRepresentation (H := C) M) (s γ)).1
    (h₀.trans (map_zero _).symm)

/-- The projection onto weight `γ • g` is conjugate under `γ` to the projection onto weight `g`. -/
theorem convolutionAction_convPrecomp_monoidCoeff_smul_basePointsRepresentation (γ : Γ) (g : G)
    (m : M) :
    convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G (γ • g))))
        (basePointsRepresentation (H := C) M (s γ) m) =
      basePointsRepresentation (H := C) M (s γ)
        (convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g))) m) := by
  have hc : monoidCoeff R G (γ • g) ∘ₗ Representation.ofMulAction R Γ G γ = monoidCoeff R G g := by
    classical
    ext g'
    simp [Finsupp.single_apply]
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  have hp (g : G) (m : M) :
      convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g))) m =
        LinearMap.tensorComponent (monoidCoeff R G g) (corestrictCoact f.toCoalgHom m) := by
    rw [DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff, weightProj_apply,
      corestrict_coact]
  rw [hp, hp, h.corestrictCoact_basePointsRepresentation, LinearMap.tensorComponent_map, hc]

/-- For a `Γ`-stable finite set `T` of weights, the projection of a representation `M` of `L` onto
its weights in `T` commutes with the coaction, so it is an endomorphism of the representation. -/
theorem coact_convolutionAction_weightSum [Finite Γ] {T : Finset G}
    (hT : ∀ (γ : Γ), ∀ g ∈ T, γ • g ∈ T) (m : M) :
    coact (R := R) (C := C) (convolutionAction (f.toCoalgHom.weightSum T) m) =
      (convolutionAction (f.toCoalgHom.weightSum T)).rTensor C (coact (R := R) (C := C) m) := by
  let P : Module.End R M := convolutionAction (f.toCoalgHom.weightSum T)
  have hΓ (γ : Γ) : P ∘ₗ basePointsRepresentation (H := C) M (s γ) =
      basePointsRepresentation (H := C) M (s γ) ∘ₗ P := by
    ext m
    simp only [P, CoalgHom.weightSum_eq_sum, map_sum, LinearMap.comp_apply, LinearMap.sum_apply]
    refine (Finset.sum_equiv (MulAction.toPerm γ) (fun g ↦ ⟨hT γ g, fun hg ↦ ?_⟩) fun g _ ↦
      (h.convolutionAction_convPrecomp_monoidCoeff_smul_basePointsRepresentation γ g m).symm).symm
    simpa using hT γ⁻¹ _ hg
  let F := h.homOfCommute P (LinearMap.ext fun m ↦ by
    simp only [P, CoalgHom.weightSum_def]
    exact (f.toCoalgHom.corestrictCoact_convolutionAction_convPrecomp _ m).symm) hΓ
  exact F.coact_apply_of_toLinearMap_eq (LinearMap.ext (h.homOfCommute_apply _ _ _)) m

/-- The linear map `sumConjHom`, which is shown below to be a morphism: the norm of the map
`m ↦ φ (m_g) • u` for the action of `Γ` on linear maps by conjugation. -/
private noncomputable def sumConj [Fintype Γ] (f : C →ₐc[R] MonoidAlgebra R G)
    (s : Γ →* WithConv (C →ₐ[R] R)) (g : G) (φ : Module.Dual R M) (u : N) : M →ₗ[R] N :=
  (Representation.linHom ((basePointsRepresentation (H := C) M).comp s)
    ((basePointsRepresentation (H := C) N).comp s)).norm
      ((φ ∘ₗ convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g)))).smulRight u)

/-- The sum of conjugates commutes with the coactions of `R[G]`: each summand is the morphism
given by a linear functional and a vector of weight `γ • g`. -/
private theorem rTensor_sumConj [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom g) :
    (sumConj f s g φ u).rTensor (MonoidAlgebra R G) ∘ₗ corestrictCoact f.toCoalgHom =
      corestrictCoact f.toCoalgHom ∘ₗ sumConj f s g φ u := by
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  let : Comodule R (MonoidAlgebra R G) N := Corestrict f.toCoalgHom
  rw [sumConj, Representation.norm, LinearMap.sum_apply, LinearMap.rTensor_sum]
  ext m
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hu' := h.basePointsRepresentation_mem_weightSpace γ hu
  rw [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at hu'
  let F := Hom.ofWeightVector (φ ∘ₗ basePointsRepresentation (H := C) M (s γ⁻¹)) hu'
  have hγ : Representation.linHom ((basePointsRepresentation (H := C) M).comp s)
      ((basePointsRepresentation (H := C) N).comp s) γ
        ((φ ∘ₗ convolutionAction (f.toCoalgHom.convPrecomp
          (toConv (monoidCoeff R G g)))).smulRight u) = F.toLinearMap := by
    ext m
    have := h.convolutionAction_convPrecomp_monoidCoeff_smul_basePointsRepresentation γ⁻¹ (γ • g) m
    rw [inv_smul_smul, DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff M _ (γ • g)]
      at this
    simp only [Representation.linHom_apply, MonoidHom.comp_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, map_smul, this]
    exact (Hom.ofWeightVector_apply (φ ∘ₗ basePointsRepresentation (H := C) M (s γ⁻¹)) hu' m).symm
  rw [hγ]
  exact LinearMap.congr_fun F.map_coact m

omit h [MulAction Γ G] in
/-- The sum of conjugates commutes with the actions of `Γ`. -/
private theorem sumConj_comp_basePointsRepresentation [Fintype Γ] (g : G) (φ : Module.Dual R M)
    (u : N) (δ : Γ) :
    sumConj f s g φ u ∘ₗ basePointsRepresentation (H := C) M (s δ) =
      basePointsRepresentation (H := C) N (s δ) ∘ₗ sumConj f s g φ u := by
  -- The norm is fixed by conjugation with `δ`.
  have hδ := Representation.self_norm_apply
    (Representation.linHom ((basePointsRepresentation (H := C) M).comp s)
      ((basePointsRepresentation (H := C) N).comp s)) δ
    ((φ ∘ₗ convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g)))).smulRight u)
  rw [← sumConj, Representation.linHom_apply] at hδ
  ext m
  have hm := LinearMap.congr_fun hδ (basePointsRepresentation (H := C) M (s δ) m)
  simpa using hm.symm

/-- **Sums of conjugates over `Γ`.** For a linear functional `φ` on `M` and a vector `u` of weight
`g` in `N`, the sum over `γ` of the conjugates of the map `m ↦ φ (m_g) • u` is a morphism `M → N`.
Here `m_g` is the component of `m` of weight `g`. -/
noncomputable def sumConjHom [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom g) : Comodule.Hom R C M N :=
  h.homOfCommute (sumConj f s g φ u) (h.rTensor_sumConj φ hu)
    (sumConj_comp_basePointsRepresentation g φ u)

/-- The formula for the sum of conjugates. -/
theorem sumConjHom_apply [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom g) (m : M) :
    h.sumConjHom φ hu m = ∑ γ : Γ,
      φ (convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g)))
        (basePointsRepresentation (H := C) M (s γ⁻¹) m)) •
        basePointsRepresentation (H := C) N (s γ) u := by
  rw [sumConjHom, homOfCommute_apply]
  simp [sumConj, Representation.norm]

/-- If `φ` is `1` at a vector `v` of weight `g` and `0` at `γ • v` for `γ ≠ 1`, then the sum of
conjugates sends `v` to `u`. -/
theorem sumConjHom_apply_of_dual [Fintype Γ] {g : G} {φ : Module.Dual R M} {v : M}
    (hv : v ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom g) (hφ : φ v = 1)
    (hφ' : ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0) {u : N}
    (hu : u ∈ DiagonalizableGroup.weightSpace N f.toCoalgHom g) :
    h.sumConjHom φ hu v = u := by
  rw [sumConjHom_apply, Finset.sum_eq_single 1]
  · simp [DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_of_mem hv, hφ]
  · intro γ _ hγ
    have hγv := h.basePointsRepresentation_mem_weightSpace γ⁻¹ hv
    by_cases hg : γ⁻¹ • g = g
    · rw [hg] at hγv
      rw [DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_of_mem hγv,
        hφ' _ (inv_ne_one.mpr hγ), zero_smul]
    · rw [DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne (Ne.symm hg)
        hγv, map_zero, zero_smul]
  · simp

end SumConj

section OrbitComodule

variable {R C G Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommMonoid G]
  [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))
  {M ι : Type*} [AddCommMonoid M] [Module R M] (b : Module.Basis (ι × Γ) R M) (wt : ι → G)

/-- The representation of `L` on `M` in which `Γ` permutes the basis `b` by multiplication on the
second index, and `b (i, γ)` has weight `γ • wt i`. It is the induction of the sum of the characters
`wt i` from `N` to `L`. -/
@[implicit_reducible]
noncomputable def orbitComodule : Comodule R C M :=
  letI : Comodule R (MonoidAlgebra R G) M := Comodule.ofWeights b fun p ↦ p.2 • wt p.1
  h.comoduleOfRepresentation (Representation.ofBasisProd b) fun γ ↦
    LinearMap.congr_fun (f := coact ∘ₗ Representation.ofBasisProd b γ)
      (g := map (Representation.ofBasisProd b γ) _ ∘ₗ coact) <| b.ext fun p ↦ by
        have h₁ (p : ι × Γ) := basis_mem_weightSpace_ofWeights b (fun p ↦ p.2 • wt p.1) p
        have h₂ := Representation.ofBasisProd_basis b γ p.2 p.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, mem_weightSpace.mp (h₁ _),
          mem_weightSpace.mp (h₁ _), map_tmul, h₂, Representation.ofMulAction_single, mul_smul]

/-- The defining basis of `orbitComodule` is a free orbit basis. -/
theorem isFreeOrbitBasis_orbitComodule :
    letI := h.orbitComodule b wt
    IsFreeOrbitBasis f s b wt := by
  let : Comodule R (MonoidAlgebra R G) M := Comodule.ofWeights b fun p ↦ p.2 • wt p.1
  let := h.orbitComodule b wt
  refine ⟨fun i ↦ DiagonalizableGroup.mem_weightSpace.mpr ?_, fun γ i δ ↦ ?_⟩
  · rw [← corestrictCoact_apply]
    refine (h.corestrictCoact_comoduleOfRepresentation _ _ _).trans ?_
    simpa using mem_weightSpace.mp
      (basis_mem_weightSpace_ofWeights b (fun p ↦ p.2 • wt p.1) (i, 1))
  · exact (h.basePointsRepresentation_comoduleOfRepresentation _ _ γ _).trans
      (Representation.ofBasisProd_basis b γ δ i)

end OrbitComodule

end IsSplitExtension

end ConstantGroup

end TauCeti
