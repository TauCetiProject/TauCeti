/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Weights of representations of an extension of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `N = D(G)` with
character group `G`, over a commutative semiring `R`. The restriction to `N` of a representation of
`L` is graded by `G`, and `γ` maps the part of weight `g` to the part of weight `γ • g`.

The building blocks are the representations with a basis `b (i, γ)`, for `i` in a set `ι` and `γ` in
`Γ`, such that `δ • b (i, γ) = b (i, δ * γ)` and `b (i, 1)` has a given weight `wt i`. A morphism
from such a representation to `V` is a choice of a vector of weight `wt i` in `V` for each `i`. In
the opposite direction, averaging over `Γ` gives morphisms into every `V` from each representation
in which the `Γ`-orbit of some vector `v` of weight `wt i` is split off freely: there is a linear
functional which is `1` on `v` and `0` on `γ • v` for `γ ≠ 1`. No division by the order of `Γ` is
needed.

## Main definitions

* `TauCeti.Comodule.restrictedWeightSpace` and `TauCeti.Comodule.restrictedWeightProj`: the weight
  spaces of the restriction to `N`, and the projections onto them.
* `TauCeti.ConstantGroup.IsFreeOrbitBasis`: a basis as above.
* `TauCeti.ConstantGroup.HasSplitOrbitWeight`: the orbit of some vector of weight `g` is split off
  freely.
* `TauCeti.ConstantGroup.IsSplitExtension.orbitHom` and
  `TauCeti.ConstantGroup.IsSplitExtension.averageHom`: the two kinds of morphisms.
* `TauCeti.ConstantGroup.IsSplitExtension.orbitComodule`: the representation with a basis as above,
  for each family `wt` of weights.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.averageHom_apply_of_dual`: the average sends `v` to the
  chosen vector.
* `TauCeti.ConstantGroup.HasSplitOrbitWeight.tensor`: tensoring with a representation of which the
  weight `g'` splits off multiplies the weight of a free orbit by `g'`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 (diagonalizable groups) and I.3
  (induction).
-/

public section

open TensorProduct WithConv TauCeti.Comodule

namespace TauCeti

namespace Comodule

variable {R C G : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  (f : C →ₗc[R] MonoidAlgebra R G)
  (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The vectors of weight `g` in the restriction of `M` along `f`. -/
@[expose] noncomputable def restrictedWeightSpace (g : G) : Submodule R M :=
  letI : Comodule R (MonoidAlgebra R G) M := Corestrict f
  weightSpace R G M g

/-- The projection onto weight `g`. -/
@[expose] noncomputable def restrictedWeightProj (g : G) : M →ₗ[R] M :=
  letI : Comodule R (MonoidAlgebra R G) M := Corestrict f
  weightProj R G M g

variable {f M}

/-- A vector has weight `g` when its coaction over `R[G]` is `m ⊗ g`. -/
theorem mem_restrictedWeightSpace {g : G} {m : M} :
    m ∈ restrictedWeightSpace f M g ↔ corestrictCoact f m = m ⊗ₜ MonoidAlgebra.single g 1 :=
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f
  mem_weightSpace

end Comodule

namespace ConstantGroup

section FreeOrbit

variable {R C G Γ : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [Monoid G] [Monoid Γ]
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N]

/-- The basis `b` of `M` is permuted freely by `Γ`, which acts by multiplication on the second
index, and `b (i, 1)` has weight `wt i`. -/
structure IsFreeOrbitBasis (f : C →ₐc[R] MonoidAlgebra R G) (s : Γ →* WithConv (C →ₐ[R] R))
    {ι : Type*} (b : Module.Basis (ι × Γ) R M) (wt : ι → G) : Prop where
  /-- The vector `b (i, 1)` has weight `wt i`. -/
  mem (i : ι) : b (i, 1) ∈ restrictedWeightSpace f.toCoalgHom M (wt i)
  /-- The action of `Γ` permutes the basis. -/
  smul (γ : Γ) (i : ι) (δ : Γ) : basePointsRepresentation (H := C) M (s γ) (b (i, δ)) = b (i, γ * δ)

/-- The `Γ`-orbit of some vector `v` of weight `g` is split off `M` freely: some linear functional
takes the value `1` at `v` and vanishes at `γ • v` for `γ ≠ 1`. -/
def HasSplitOrbitWeight (f : C →ₐc[R] MonoidAlgebra R G) (s : Γ →* WithConv (C →ₐ[R] R))
    (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M] (g : G) : Prop :=
  ∃ v ∈ restrictedWeightSpace f.toCoalgHom M g, ∃ φ : Module.Dual R M, φ v = 1 ∧
    ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0

variable {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}

/-- Unfolding `HasSplitOrbitWeight`. -/
theorem hasSplitOrbitWeight_iff {g : G} : HasSplitOrbitWeight f s M g ↔
    ∃ v ∈ restrictedWeightSpace f.toCoalgHom M g, ∃ φ : Module.Dual R M, φ v = 1 ∧
      ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0 :=
  Iff.rfl

/-- If the orbit of a vector of weight `g` is split off freely, then the weight `g` splits off. -/
theorem HasSplitOrbitWeight.exists_eq_one {g : G} (h : HasSplitOrbitWeight f s M g) :
    ∃ v ∈ restrictedWeightSpace f.toCoalgHom M g, ∃ φ : Module.Dual R M, φ v = 1 :=
  let ⟨v, hv, φ, hφ, _⟩ := h
  ⟨v, hv, φ, hφ⟩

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
    (hN : ∃ w ∈ restrictedWeightSpace f.toCoalgHom N g', ∃ ψ : Module.Dual R N, ψ w = 1) :
    HasSplitOrbitWeight f s (M ⊗[R] N) (g * g') := by
  obtain ⟨v, hv, φ, hφ, hφ'⟩ := hM
  obtain ⟨w, hw, ψ, hψ⟩ := hN
  refine ⟨v ⊗ₜ w, ?_, LinearMap.mul' R R ∘ₗ map φ ψ, by simp [hφ, hψ], fun γ hγ ↦ ?_⟩
  · let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
    let : Comodule R (MonoidAlgebra R G) N := Corestrict f.toCoalgHom
    rw [mem_restrictedWeightSpace, corestrictCoact_eq_lTensor]
    exact (LinearMap.congr_fun (tensorCoact_corestrict f) (v ⊗ₜ w)).symm.trans
      (mem_weightSpace.mp (tmul_mem_weightSpace_tensor hv hw))
  · simp [basePointsRepresentation_tensor_tmul, hφ' γ hγ]

end Tensor

end FreeOrbit

namespace IsSplitExtension

section FreeOrbit

variable {R C G Γ : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [CommMonoid G]
  [Group Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))
  {M N : Type*} [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]
  [Comodule R C N]

omit [CommMonoid G] [MulAction Γ G] in
private theorem basePointsRepresentation_mul_apply (s : Γ →* WithConv (C →ₐ[R] R)) (γ δ : Γ)
    (m : M) :
    basePointsRepresentation (H := C) M (s γ) (basePointsRepresentation (H := C) M (s δ) m) =
      basePointsRepresentation (H := C) M (s (γ * δ)) m := by
  rw [map_mul, map_mul, mul_apply_eq_comp]

include h

/-- The element `γ` sends vectors of weight `g` to vectors of weight `γ • g`. -/
theorem basePointsRepresentation_mem_restrictedWeightSpace (γ : Γ) {g : G} {m : M}
    (hm : m ∈ restrictedWeightSpace f.toCoalgHom M g) :
    basePointsRepresentation (H := C) M (s γ) m ∈ restrictedWeightSpace f.toCoalgHom M (γ • g) := by
  rw [mem_restrictedWeightSpace, h.corestrictCoact_basePointsRepresentation,
    mem_restrictedWeightSpace.mp hm, map_tmul, Representation.ofMulAction_single]

/-- The weights of a representation of `L` are stable under `Γ`. -/
theorem restrictedWeightSpace_smul_ne_bot (γ : Γ) {g : G}
    (hg : restrictedWeightSpace f.toCoalgHom M g ≠ ⊥) :
    restrictedWeightSpace f.toCoalgHom M (γ • g) ≠ ⊥ := by
  obtain ⟨m, hm, hm₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
  refine Submodule.ne_bot_iff _ |>.mpr
    ⟨_, h.basePointsRepresentation_mem_restrictedWeightSpace γ hm, fun h₀ ↦ hm₀ ?_⟩
  have := basePointsRepresentation_mul_apply s γ⁻¹ γ m
  rwa [h₀, map_zero, inv_mul_cancel, map_one, map_one, one_apply_eq_self, eq_comm] at this

/-- The projection onto weight `γ • g` is conjugate under `γ` to the projection onto weight `g`. -/
theorem restrictedWeightProj_smul (γ : Γ) (g : G) (m : M) :
    restrictedWeightProj f.toCoalgHom M (γ • g) (basePointsRepresentation (H := C) M (s γ) m) =
      basePointsRepresentation (H := C) M (s γ) (restrictedWeightProj f.toCoalgHom M g m) := by
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  have hc : monoidCoeff R G (γ • g) ∘ₗ Representation.ofMulAction R Γ G γ = monoidCoeff R G g := by
    classical
    ext g'
    simp [Finsupp.single_apply]
  rw [restrictedWeightProj, restrictedWeightProj, weightProj_apply, weightProj_apply]
  refine congr(LinearMap.tensorComponent _
    $(h.corestrictCoact_basePointsRepresentation γ m)).trans ?_
  rw [LinearMap.tensorComponent_map, hc]
  -- The coaction of `Corestrict` is `corestrictCoact` by definition.
  rfl

section Average

/-- The linear map `averageHom`, which is shown below to be a morphism. -/
private noncomputable def average [Fintype Γ] (f : C →ₐc[R] MonoidAlgebra R G)
    (s : Γ →* WithConv (C →ₐ[R] R)) (g : G) (φ : Module.Dual R M) (u : N) : M →ₗ[R] N :=
  ∑ γ : Γ, (φ ∘ₗ restrictedWeightProj f.toCoalgHom M g ∘ₗ
    basePointsRepresentation (H := C) M (s γ⁻¹)).smulRight
      (basePointsRepresentation (H := C) N (s γ) u)

/-- The average commutes with the coactions of `R[G]`: each summand is the morphism given by a
linear functional and a vector of weight `γ • g`. -/
private theorem rTensor_average [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ restrictedWeightSpace f.toCoalgHom N g) :
    (average f s g φ u).rTensor (MonoidAlgebra R G) ∘ₗ corestrictCoact f.toCoalgHom =
      corestrictCoact f.toCoalgHom ∘ₗ average f s g φ u := by
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  let : Comodule R (MonoidAlgebra R G) N := Corestrict f.toCoalgHom
  rw [average, LinearMap.rTensor_sum]
  ext m
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  let F := Hom.ofWeightVector (φ ∘ₗ basePointsRepresentation (H := C) M (s γ⁻¹))
    (h.basePointsRepresentation_mem_restrictedWeightSpace γ hu)
  have hγ : (φ ∘ₗ restrictedWeightProj f.toCoalgHom M g ∘ₗ
      basePointsRepresentation (H := C) M (s γ⁻¹)).smulRight
        (basePointsRepresentation (H := C) N (s γ) u) = F.toLinearMap := by
    ext m
    have := h.restrictedWeightProj_smul γ⁻¹ (γ • g) m
    rw [inv_smul_smul] at this
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, this]
    exact (Hom.ofWeightVector_apply (φ ∘ₗ basePointsRepresentation (H := C) M (s γ⁻¹))
      (h.basePointsRepresentation_mem_restrictedWeightSpace γ hu) m).symm
  rw [hγ]
  exact LinearMap.congr_fun F.map_coact m

omit h [MulAction Γ G] in
/-- The average commutes with the actions of `Γ`. -/
private theorem average_comp_basePointsRepresentation [Fintype Γ] (g : G) (φ : Module.Dual R M)
    (u : N) (δ : Γ) :
    average f s g φ u ∘ₗ basePointsRepresentation (H := C) M (s δ) =
      basePointsRepresentation (H := C) N (s δ) ∘ₗ average f s g φ u := by
  ext m
  simp only [average, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum,
    map_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft δ⁻¹) _ _ fun γ ↦ ?_
  rw [basePointsRepresentation_mul_apply, basePointsRepresentation_mul_apply]
  simp

/-- **Averages over `Γ`.** For a linear functional `φ` on `M` and a vector `u` of weight `g` in `N`,
the sum over `γ` of the conjugates of the map `m ↦ φ (m_g) • u` is a morphism `M → N`. Here `m_g` is
the component of `m` of weight `g`. -/
noncomputable def averageHom [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ restrictedWeightSpace f.toCoalgHom N g) : Comodule.Hom R C M N :=
  h.homOfCommute (average f s g φ u) (h.rTensor_average φ hu)
    (average_comp_basePointsRepresentation g φ u)

/-- The formula for the average. -/
theorem averageHom_apply [Fintype Γ] {g : G} (φ : Module.Dual R M) {u : N}
    (hu : u ∈ restrictedWeightSpace f.toCoalgHom N g) (m : M) :
    h.averageHom φ hu m = ∑ γ : Γ, φ (restrictedWeightProj f.toCoalgHom M g
      (basePointsRepresentation (H := C) M (s γ⁻¹) m)) •
        basePointsRepresentation (H := C) N (s γ) u := by
  rw [averageHom, homOfCommute_apply]
  simp [average]

/-- If `φ` is `1` at a vector `v` of weight `g` and `0` at `γ • v` for `γ ≠ 1`, then the average
sends `v` to `u`. -/
theorem averageHom_apply_of_dual [Fintype Γ] {g : G} {φ : Module.Dual R M} {v : M}
    (hv : v ∈ restrictedWeightSpace f.toCoalgHom M g) (hφ : φ v = 1)
    (hφ' : ∀ γ ≠ 1, φ (basePointsRepresentation (H := C) M (s γ) v) = 0) {u : N}
    (hu : u ∈ restrictedWeightSpace f.toCoalgHom N g) :
    h.averageHom φ hu v = u := by
  let : Comodule R (MonoidAlgebra R G) M := Corestrict f.toCoalgHom
  rw [averageHom_apply, Finset.sum_eq_single 1]
  · have : restrictedWeightProj f.toCoalgHom M g v = v := weightProj_of_mem hv
    simp [this, hφ]
  · intro γ _ hγ
    have hγv := h.basePointsRepresentation_mem_restrictedWeightSpace γ⁻¹ hv
    by_cases hg : γ⁻¹ • g = g
    · rw [hg] at hγv
      have : restrictedWeightProj f.toCoalgHom M g _ = _ := weightProj_of_mem hγv
      rw [this, hφ' _ (inv_ne_one.mpr hγ), zero_smul]
    · have : restrictedWeightProj f.toCoalgHom M g _ = 0 :=
        weightProj_of_mem_of_ne (Ne.symm hg) hγv
      rw [this, map_zero, zero_smul]
  · simp

end Average

section Orbit

variable [Finite Γ] {ι : Type*} {b : Module.Basis (ι × Γ) R M} {wt : ι → G}

omit [Finite Γ] in
/-- The vector `b (i, γ)` of a free orbit basis has weight `γ • wt i`. -/
theorem isFreeOrbitBasis_mem (hb : IsFreeOrbitBasis f s b wt) (p : ι × Γ) :
    b p ∈ restrictedWeightSpace f.toCoalgHom M (p.2 • wt p.1) := by
  have := h.basePointsRepresentation_mem_restrictedWeightSpace p.2 (hb.mem p.1)
  rwa [hb.smul, mul_one] at this

/-- **Morphisms out of a representation with a free orbit basis.** Vectors `u i` of weight `wt i` in
`N` give a morphism with `b (i, γ) ↦ γ • u i`. -/
noncomputable def orbitHom (hb : IsFreeOrbitBasis f s b wt) (u : ι → N)
    (hu : ∀ i, u i ∈ restrictedWeightSpace f.toCoalgHom N (wt i)) : Comodule.Hom R C M N :=
  h.homOfCommute (b.constr R fun p ↦ basePointsRepresentation (H := C) N (s p.2) (u p.1))
    (b.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, b.constr_basis,
        mem_restrictedWeightSpace.mp (h.isFreeOrbitBasis_mem hb p),
        mem_restrictedWeightSpace.mp
          (h.basePointsRepresentation_mem_restrictedWeightSpace _ (hu _)),
        LinearMap.rTensor_tmul, b.constr_basis])
    (fun γ ↦ b.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, b.constr_basis, hb.smul, b.constr_basis,
        basePointsRepresentation_mul_apply])

/-- The morphism `orbitHom` sends `b (i, γ)` to `γ • u i`. -/
@[simp]
theorem orbitHom_basis (hb : IsFreeOrbitBasis f s b wt) (u : ι → N)
    (hu : ∀ i, u i ∈ restrictedWeightSpace f.toCoalgHom N (wt i)) (p : ι × Γ) :
    h.orbitHom hb u hu (b p) = basePointsRepresentation (H := C) N (s p.2) (u p.1) := by
  rw [orbitHom, homOfCommute_apply, b.constr_basis]

end Orbit

end FreeOrbit

section OrbitComodule

variable {R C G Γ : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [CommMonoid G]
  [Group Γ] [Finite Γ] [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G}
  {s : Γ →* WithConv (C →ₐ[R] R)} (h : IsSplitExtension f s (.ofMulAction R Γ G))
  {M ι : Type*} [AddCommMonoid M] [Module R M] (b : Module.Basis (ι × Γ) R M) (wt : ι → G)

/-- The action `γ • b (i, δ) = b (i, γ * δ)`. -/
private noncomputable def permRepresentation : Representation R Γ M where
  toFun γ := b.constr R fun p ↦ b (p.1, γ * p.2)
  map_one' := b.ext fun p ↦ by simp
  map_mul' γ δ := b.ext fun p ↦ by simp [mul_assoc]

/-- The representation of `L` on `M` in which `Γ` permutes the basis `b` by multiplication on the
second index, and `b (i, γ)` has weight `γ • wt i`. It is the induction of the sum of the characters
`wt i` from `N` to `L`. -/
@[implicit_reducible]
noncomputable def orbitComodule : Comodule R C M :=
  letI : Comodule R (MonoidAlgebra R G) M := Comodule.ofWeights b fun p ↦ p.2 • wt p.1
  h.comoduleOfRepresentation (permRepresentation b) fun γ ↦
    LinearMap.congr_fun (f := coact ∘ₗ permRepresentation b γ)
      (g := map (permRepresentation b γ) _ ∘ₗ coact) <| b.ext fun p ↦ by
        have h₁ (p : ι × Γ) := basis_mem_weightSpace_ofWeights b (fun p ↦ p.2 • wt p.1) p
        have h₂ : permRepresentation b γ (b p) = b (p.1, γ * p.2) := b.constr_basis R _ p
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, mem_weightSpace.mp (h₁ _),
          mem_weightSpace.mp (h₁ _), map_tmul, h₂, Representation.ofMulAction_single, mul_smul]

/-- The defining basis of `orbitComodule` is a free orbit basis. -/
theorem isFreeOrbitBasis_orbitComodule :
    letI := h.orbitComodule b wt
    IsFreeOrbitBasis f s b wt := by
  let : Comodule R (MonoidAlgebra R G) M := Comodule.ofWeights b fun p ↦ p.2 • wt p.1
  let := h.orbitComodule b wt
  refine ⟨fun i ↦ mem_restrictedWeightSpace.mpr ?_, fun γ i δ ↦ ?_⟩
  · refine (h.corestrictCoact_comoduleOfRepresentation _ _ _).trans ?_
    simpa using mem_weightSpace.mp
      (basis_mem_weightSpace_ofWeights b (fun p ↦ p.2 • wt p.1) (i, 1))
  · exact (h.basePointsRepresentation_comoduleOfRepresentation _ _ γ _).trans
      (b.constr_basis R _ (i, δ))

end OrbitComodule

end IsSplitExtension

end ConstantGroup

end TauCeti
