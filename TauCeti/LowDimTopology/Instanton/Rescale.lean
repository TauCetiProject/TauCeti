/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Instanton.ReducedHomology

/-!
# Rescaling reducible maps, and the normalization `v = ν / 2`

For scalars `a` and `b`, the maps `(a δ, b δ', a b ν)` again satisfy `δ d = 0`, `d δ' = 0` and
`d ν - ν d + 2 δ' δ = 0`: the extra term `2 δ' δ` and the commutator `d ν - ν d` are both scaled by
`a b`. This rescaling multiplies the `j`-th iterates by `a (a b)ʲ` and `b (a b)ʲ`:

`(a δ) (a b ν)ʲ = a (a b)ʲ δ νʲ`,  `(a b ν)ʲ (b δ'(1)) = b (a b)ʲ νʲ δ'(1)`.

When `a` and `b` are units these factors are units, so Frøyshov's reduced cycles `Z(I)`, reduced
boundaries `B(I)` and reduced homology `Î = Z(I) / B(I)` are unchanged, while the descended point
map `u` is multiplied by `a b`. For example, `a = b = -1` changes the signs of both `δ` and `δ'`,
leaving `Î` and `u` as they are.

The main instance is Scaduto's normalization of the point map. The integral relation carries the
coefficient `2`, so over a ring in which `2` is invertible, such as `ℤ[1/2]` (reached from the
integral counts by `TauCeti.Instanton.ReducibleMaps.baseChange`), one may set `v = ν / 2`. Then

`d v - v d + δ' δ = 0`,

with the original `δ` and `δ'`, and `(δ, δ' / 2, v)` is the rescaling with `a = 1`, `b = 1 / 2`
(`TauCeti.Instanton.ReducibleMaps.half`). Its `j`-th iterates are those of `(δ, δ', ν)` scaled
by the units `2⁻ʲ` and `2⁻ʲ⁻¹`; so the subquotient defined by the iterates `δ vʲ` and `vʲ δ'(1)` is
the reduced homology `Î`, on which `u = 2 v`. Over `ℤ` itself no such division is available, and
the integral package is kept separately.

## Main definitions and results

* `TauCeti.Instanton.ReducibleMaps.rescale`: the reducible maps `(a δ, b δ', a b ν)`, with iterates
  computed by `TauCeti.Instanton.ReducibleMaps.rescale_δIter` and
  `TauCeti.Instanton.ReducibleMaps.rescale_δ'Iter`.
* `TauCeti.Instanton.ReducibleMaps.reducedCycles_rescale`,
  `TauCeti.Instanton.ReducibleMaps.reducedBoundaries_rescale`: for units `a`, `b`, the rescaling
  has the same `Z(I)` and `B(I)`.
* `TauCeti.Instanton.ReducibleMaps.reducedHomologyRescaleEquiv`: the resulting identification of
  reduced homologies, under which the point map is multiplied by `a b`
  (`TauCeti.Instanton.ReducibleMaps.reducedPointMap_comp_reducedHomologyRescaleEquiv`).
* `TauCeti.Instanton.ReducibleMaps.half`: when `2` is invertible, the package with point map
  `v = ν / 2`, satisfying `d v - v d + δ' δ = 0` (`TauCeti.Instanton.ReducibleMaps.d_half_ν_apply`).
* `TauCeti.Instanton.ReducibleMaps.reducedHomologyHalfEquiv_comp_reducedPointMap`: `u = 2 v` on
  the reduced homology.

## References

* K. A. Frøyshov, *Equivariant aspects of Yang–Mills Floer theory*, Topology 41 (2002),
  Section 2 and Definition 1, in the dual cohomological convention.
* C. Scaduto, *Instantons and odd Khovanov homology*, J. Topology 8 (2015), Sections 9.2–9.3.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti.Instanton.ReducibleMaps

variable {R : Type*} [CommRing R] {C : ChainComplex (ModuleCat R) (ZMod 8)} (D : ReducibleMaps C)

/-! ### Rescaling -/

section Rescale

variable (a b : R)

/-- The **rescaling** of reducible maps by scalars `a` and `b`: the reducible maps
`(a δ, b δ', a b ν)`. -/
def rescale : ReducibleMaps C where
  δ i := a • D.δ i
  δ' i := b • D.δ' i
  ν i j := (a * b) • D.ν i j
  δ_eq_zero i hi := by rw [D.δ_eq_zero i hi, smul_zero]
  δ'_eq_zero i hi := by rw [D.δ'_eq_zero i hi, smul_zero]
  ν_eq_zero i j hij := by rw [D.ν_eq_zero i j hij, smul_zero]
  δ_comp_d i j := by rw [LinearMap.smul_comp, D.δ_comp_d, smul_zero]
  d_δ' i j := by rw [map_smul, D.d_δ', smul_zero]
  comm i j := by
    -- The relation of the rescaling is `a b` times the relation of `D`.
    rw [← smul_zero (a * b), ← D.comm i j]
    ext x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul, smul_add, smul_sub, smul_smul]
    module

@[simp]
lemma rescale_δ (i : ZMod 8) : (D.rescale a b).δ i = a • D.δ i := (rfl)

@[simp]
lemma rescale_δ' (i : ZMod 8) : (D.rescale a b).δ' i = b • D.δ' i := (rfl)

@[simp]
lemma rescale_ν (i j : ZMod 8) : (D.rescale a b).ν i j = (a * b) • D.ν i j := (rfl)

/-- Rescaling by `1` and `1` does nothing. -/
@[simp]
lemma rescale_one_one : D.rescale 1 1 = D := by
  ext <;> simp

/-- Rescaling twice is rescaling by the products of the scalars. -/
@[simp]
lemma rescale_rescale (a' b' : R) :
    (D.rescale a b).rescale a' b' = D.rescale (a' * a) (b' * b) := by
  ext <;> simp [smul_smul, mul_mul_mul_comm]

/-- The iterates `δ νᵏ` of the rescaling are scaled by `a (a b)ᵏ`. -/
@[simp]
theorem rescale_δIter (k : ℕ) (i : ZMod 8) :
    (D.rescale a b).δIter k i = (a * (a * b) ^ k) • D.δIter k i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [δIter_succ, ih, rescale_ν, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul,
      δIter_succ]
    ring_nf

/-- The iterates `νᵏ δ'(1)` of the rescaling are scaled by `b (a b)ᵏ`. -/
@[simp]
theorem rescale_δ'Iter (k : ℕ) (i : ZMod 8) :
    (D.rescale a b).δ'Iter k i = (b * (a * b) ^ k) • D.δ'Iter k i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [δ'Iter_succ _ k rfl, ih, rescale_ν, LinearMap.smul_apply, map_smul, smul_smul,
      δ'Iter_succ _ k rfl]
    ring_nf

/-- The square `ν²` of the rescaling is scaled by `(a b)²`. -/
@[simp]
theorem rescale_νSq (i : ZMod 8) : (D.rescale a b).νSq i = (a * b) ^ 2 • D.νSq i := by
  ext x
  simp [νSq_apply, smul_smul, sq]

/-- The maps `δⱼ` on homology of the rescaling are scaled by `a (a b)ʲ`. -/
@[simp]
theorem rescale_homologyδ (k : ℕ) (i : ZMod 8) :
    (D.rescale a b).homologyδ k i = (a * (a * b) ^ k) • D.homologyδ k i := by
  ext x
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  rw [homologyδ_moduleCatKerHomologyClass, rescale_δIter, LinearMap.smul_apply,
    LinearMap.smul_apply, homologyδ_moduleCatKerHomologyClass]

/-- The classes `δ'ⱼ` of the rescaling are scaled by `b (a b)ʲ`. -/
@[simp]
theorem rescale_homologyδ' (k : ℕ) (i : ZMod 8) :
    (D.rescale a b).homologyδ' k i = (b * (a * b) ^ k) • D.homologyδ' k i := by
  rw [homologyδ'_def, homologyδ'_def, ← map_smul]
  exact congrArg _ (Subtype.ext (D.rescale_δ'Iter a b k i))

/-- Rescaling can only enlarge `Z(I)`. -/
theorem reducedCycles_le_rescale (i : ZMod 8) :
    D.reducedCycles i ≤ (D.rescale a b).reducedCycles i := fun _ hx ↦
  (D.rescale a b).mem_reducedCycles_iff.2 fun k ↦ by
    rw [rescale_homologyδ, LinearMap.smul_apply, D.mem_reducedCycles_iff.1 hx k, smul_zero]

/-- Rescaling can only shrink `B(I)`. -/
theorem reducedBoundaries_rescale_le (i : ZMod 8) :
    (D.rescale a b).reducedBoundaries i ≤ D.reducedBoundaries i :=
  (D.rescale a b).reducedBoundaries_le_iff.2 fun k ↦ by
    rw [rescale_homologyδ']
    exact Submodule.smul_mem _ _ (D.homologyδ'_mem_reducedBoundaries k i)

variable {a b} (ha : IsUnit a) (hb : IsUnit b)
include ha hb

/-- Rescaling by units does not change `Z(I)`. -/
theorem reducedCycles_rescale (i : ZMod 8) :
    (D.rescale a b).reducedCycles i = D.reducedCycles i := by
  refine le_antisymm (fun x hx ↦ D.mem_reducedCycles_iff.2 fun k ↦ ?_)
    (D.reducedCycles_le_rescale a b i)
  have h := (D.rescale a b).mem_reducedCycles_iff.1 hx k
  rwa [rescale_homologyδ, LinearMap.smul_apply,
    (ha.mul ((ha.mul hb).pow k)).smul_eq_zero] at h

/-- Rescaling by units does not change `B(I)`. -/
theorem reducedBoundaries_rescale (i : ZMod 8) :
    (D.rescale a b).reducedBoundaries i = D.reducedBoundaries i := by
  refine le_antisymm (D.reducedBoundaries_rescale_le a b i)
    (D.reducedBoundaries_le_iff.2 fun k ↦ ?_)
  obtain ⟨c, hc⟩ := hb.mul ((ha.mul hb).pow k)
  have h := (D.rescale a b).homologyδ'_mem_reducedBoundaries k i
  rw [rescale_homologyδ', ← hc, ← Units.smul_def, Submodule.smul_mem_iff'] at h
  exact h

/-- For units `a` and `b`, the reduced homology `Î` of `D` is the reduced homology of its
rescaling: both are the same subquotient `Z(I) / B(I)` of the homology. -/
def reducedHomologyRescaleEquiv (i : ZMod 8) :
    D.reducedHomology i ≃ₗ[R] (D.rescale a b).reducedHomology i :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (D.reducedCycles_rescale ha hb i).symm) <| by
    ext ⟨x, hx⟩
    simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofEq_symm, Submodule.subtype_apply, LinearEquiv.coe_ofEq_apply,
      D.reducedBoundaries_rescale ha hb]

/-- The identification `Î(D) ≃ Î(D.rescale a b)` is the identity on classes. -/
@[simp]
theorem reducedHomologyRescaleEquiv_mk {i : ZMod 8} (x : D.reducedCycles i) :
    D.reducedHomologyRescaleEquiv ha hb i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, by rw [D.reducedCycles_rescale ha hb i]; exact x.property⟩ :=
  (rfl)

/-- Under `Î(D) ≃ Î(D.rescale a b)`, the point map of the rescaling is `a b` times the point map
`u` of `D`. -/
theorem reducedPointMap_comp_reducedHomologyRescaleEquiv (i : ZMod 8) :
    (D.rescale a b).reducedPointMap i ∘ₗ (D.reducedHomologyRescaleEquiv ha hb i).toLinearMap =
      (a * b) •
        ((D.reducedHomologyRescaleEquiv ha hb (i - 4)).toLinearMap ∘ₗ D.reducedPointMap i) := by
  ext ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    Submodule.mkQ_apply, reducedHomologyRescaleEquiv_mk, reducedPointMap_mk,
    ← Submodule.Quotient.mk_smul]
  congr 1
  refine Subtype.ext ?_
  rw [SetLike.val_smul, ← map_smul]
  -- The point map of the rescaling is `(a * b) • D.ν` (`rescale_ν`), applied to `z`.
  exact congrArg (C.moduleCatKerHomologyClass _)
    (Subtype.ext (LinearMap.smul_apply (a * b) (D.ν i (i - 4)) z))

end Rescale

/-! ### The normalization `v = ν / 2` -/

section Half

variable [Invertible (2 : R)]

/-- When `2` is invertible, Scaduto's normalization of the reducible maps: the package
`(δ, δ' / 2, v)` with point map `v = ν / 2`. With the original `δ'` its relation reads
`d v - v d + δ' δ = 0` (`TauCeti.Instanton.ReducibleMaps.d_half_ν_apply`). -/
def half : ReducibleMaps C :=
  D.rescale 1 (⅟2 : R)

lemma half_eq_rescale : D.half = D.rescale 1 (⅟2 : R) := (rfl)

@[simp]
lemma half_δ (i : ZMod 8) : D.half.δ i = D.δ i := by
  rw [half_eq_rescale, rescale_δ, one_smul]

@[simp]
lemma half_δ' (i : ZMod 8) : D.half.δ' i = (⅟2 : R) • D.δ' i := by
  rw [half_eq_rescale, rescale_δ']

@[simp]
lemma half_ν (i j : ZMod 8) : D.half.ν i j = (⅟2 : R) • D.ν i j := by
  rw [half_eq_rescale, rescale_ν, one_mul]

/-- **Scaduto's relation** `d v - v d + δ' δ = 0` for `v = ν / 2` and the original `δ`, `δ'`, on an
element and for any presentation of the degrees. -/
lemma d_half_ν_apply {i m n j : ZMod 8} (hm : m + 1 = i) (hn : j + 1 = n) (x : C.X i) :
    (C.d n j).hom (D.half.ν i n x) = D.half.ν m j ((C.d i m).hom x) - D.δ i x • D.δ' j := by
  have h := D.half.d_ν_apply hm hn x
  rwa [half_δ, half_δ', smul_smul, mul_right_comm, mul_invOf_self', one_mul] at h

/-- The `k`-th iterate `δ vᵏ` is `2⁻ᵏ δ νᵏ`. -/
@[simp]
theorem half_δIter (k : ℕ) (i : ZMod 8) : D.half.δIter k i = (⅟2 : R) ^ k • D.δIter k i := by
  rw [half_eq_rescale, rescale_δIter, one_mul, one_mul]

/-- The `k`-th iterate `vᵏ δ'(1) / 2` is `2⁻ᵏ⁻¹ νᵏ δ'(1)`. -/
@[simp]
theorem half_δ'Iter (k : ℕ) (i : ZMod 8) :
    D.half.δ'Iter k i = (⅟2 : R) ^ (k + 1) • D.δ'Iter k i := by
  rw [half_eq_rescale, rescale_δ'Iter, one_mul, pow_succ', mul_comm]

/-- The square `v²` is `2⁻² ν²`. -/
@[simp]
theorem half_νSq (i : ZMod 8) : D.half.νSq i = (⅟2 : R) ^ 2 • D.νSq i := by
  rw [half_eq_rescale, rescale_νSq, one_mul]

/-- The maps `δⱼ` on homology of the normalization `v = ν / 2` are `2⁻ʲ δⱼ`. -/
@[simp]
theorem half_homologyδ (k : ℕ) (i : ZMod 8) :
    D.half.homologyδ k i = (⅟2 : R) ^ k • D.homologyδ k i := by
  rw [half_eq_rescale, rescale_homologyδ, one_mul, one_mul]

/-- The classes `δ'ⱼ` of the normalization `v = ν / 2` are `2⁻ʲ⁻¹ δ'ⱼ`. -/
@[simp]
theorem half_homologyδ' (k : ℕ) (i : ZMod 8) :
    D.half.homologyδ' k i = (⅟2 : R) ^ (k + 1) • D.homologyδ' k i := by
  rw [half_eq_rescale, rescale_homologyδ', one_mul, pow_succ', mul_comm]

/-- The point map `v = ν / 2` defines the same `Z(I)` as `ν`. -/
@[simp]
theorem reducedCycles_half (i : ZMod 8) : D.half.reducedCycles i = D.reducedCycles i :=
  D.reducedCycles_rescale isUnit_one (isUnit_of_invertible _) i

/-- The point map `v = ν / 2` defines the same `B(I)` as `ν`. -/
@[simp]
theorem reducedBoundaries_half (i : ZMod 8) : D.half.reducedBoundaries i = D.reducedBoundaries i :=
  D.reducedBoundaries_rescale isUnit_one (isUnit_of_invertible _) i

/-- The identification of `Î` with the reduced homology of the normalization `v = ν / 2`: both
are the same subquotient `Z(I) / B(I)` of the homology. -/
def reducedHomologyHalfEquiv (i : ZMod 8) : D.reducedHomology i ≃ₗ[R] D.half.reducedHomology i :=
  D.reducedHomologyRescaleEquiv isUnit_one (isUnit_of_invertible _) i

/-- The identification `Î(D) ≃ Î(D.half)` is the identity on classes. -/
@[simp]
theorem reducedHomologyHalfEquiv_mk {i : ZMod 8} (x : D.reducedCycles i) :
    D.reducedHomologyHalfEquiv i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, by rw [reducedCycles_half]; exact x.property⟩ :=
  (rfl)

/-- **`u = 2 v`.** Under the identification of `Î` with the reduced homology of the normalization
`v = ν / 2`, the point map `u` induced by `ν` is twice the map induced by `v`. -/
theorem reducedHomologyHalfEquiv_comp_reducedPointMap (i : ZMod 8) :
    (D.reducedHomologyHalfEquiv (i - 4)).toLinearMap ∘ₗ D.reducedPointMap i =
      (2 : R) • (D.half.reducedPointMap i ∘ₗ (D.reducedHomologyHalfEquiv i).toLinearMap) := by
  have h := D.reducedPointMap_comp_reducedHomologyRescaleEquiv isUnit_one
    (isUnit_of_invertible (⅟2 : R)) i
  rw [one_mul] at h
  rw [reducedHomologyHalfEquiv, reducedHomologyHalfEquiv]
  -- `D.half` is by definition `D.rescale 1 ⅟2`; rewriting with `half_eq_rescale` is not possible
  -- here, since the types of the identifications depend on it.
  change _ = (2 : R) • ((D.rescale 1 (⅟2 : R)).reducedPointMap i ∘ₗ _)
  rw [h, smul_smul, mul_invOf_self, one_smul]
  rfl

end Half

end TauCeti.Instanton.ReducibleMaps
