/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UnipotentRadical
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The conjugation modulus of the intersection of two unipotent radicals

Let `F` be a nonarchimedean local field, let `N` be the group of upper unitriangular matrices in
`GL m F`, and let `N'` be the group of block upper unitriangular matrices for a second ranking `c`
of the indices. For a permutation `w` and `c = w⁻¹`, the group `N'` is `w N w⁻¹`, for the
permutation matrix of `w`. This file computes the factor by which conjugation by a diagonal matrix
`t = diag(d)` scales Haar measure on `N ∩ N'`:

`mod_{N ∩ N'}(t) = |∏_{i < j, c i < c j} dᵢ / dⱼ|`.

It also proves the identity of roots that compares this factor with the modulus characters of `t`
and of `w⁻¹ t w` for the group of upper triangular matrices: the product of the last two is the
square of the first one, for `c = w⁻¹`. In terms of the positive roots `Φ⁺`, this is the identity
`∑_{Φ⁺} α + ∑_{w Φ⁺} α = 2 ∑_{Φ⁺ ∩ w Φ⁺} α`, because `-Φ⁺` and `Φ⁺` partition the roots.

The unipotent group is given as a subgroup `U` of a subgroup `P` of `GL m F`, so that the result
applies to the subgroups of a parabolic subgroup.

## Main results

* `TauCeti.conjModulus_of_mem_iff_unitriangular`: the conjugation modulus of `N ∩ N'`.
* `TauCeti.borelModulusChar_mul_borelModulusChar_comp_perm`: the identity of roots.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and §6.3.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix ValuativeRel

namespace TauCeti

variable {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]

section Determinant

variable {R : Type*} [CommRing R]

/-- The coordinates of a matrix that is strictly block upper triangular for two rankings `b` and
`c`: the entries at the pairs `(i, j)` with `b i < b j` and `c i < c j`. -/
private def infStrictBlockTriangularEquiv (b : m → α) (c : m → β) :
    ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) ≃ₗ[R]
      ({p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} → R) where
  toFun X p := X.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if h : b i < b j ∧ c i < c j then f ⟨(i, j), h⟩ else 0,
    mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by simp [h.not_gt],
    mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by simp [h.not_gt]⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : b i < b j ∧ c i < c j
    · simp [h]
    · simp only [Matrix.of_apply, h, dite_false]
      obtain h | h := not_and_or.1 h
      · exact (mem_strictBlockTriangularSubmodule.1 X.property.1 (not_lt.1 h)).symm
      · exact (mem_strictBlockTriangularSubmodule.1 X.property.2 (not_lt.1 h)).symm
  right_inv f := funext fun p ↦ by simp [p.property]

omit [DecidableEq m] in
/-- The determinant of `X ↦ diag(d) X diag(d)⁻¹` on the matrices that are strictly block upper
triangular for both `b` and `c`. -/
private theorem det_eq_prod_of_forall_apply_eq {b : m → α} {c : m → β} (d : m → Rˣ)
    {f : Module.End R ↥(strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c)}
    (hf : ∀ X i j, (f X).val i j = d i * X.val i j * ↑(d j)⁻¹) :
    LinearMap.det f =
      ((∏ p : m × m with b p.1 < b p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Rˣ) : R) := by
  classical
  let e := infStrictBlockTriangularEquiv (R := R) b c
  have h : e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap =
      (Matrix.diagonal fun p : {p : m × m // b p.1 < b p.2 ∧ c p.1 < c p.2} ↦
        ((d p.val.1 * (d p.val.2)⁻¹ : Rˣ) : R)).mulVecLin := by
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    obtain ⟨X, rfl⟩ := e.surjective x
    have h₁ : e (f X) p = (f X).val p.val.1 p.val.2 := rfl
    have h₂ : e X p = X.val p.val.1 p.val.2 := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply, h₁, hf,
      Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, h₂, Units.val_mul]
    ring
  rw [← LinearMap.det_conj f e, h, Matrix.det_mulVecLin, Matrix.det_diagonal, Units.coe_prod]
  exact (Finset.prod_subtype (Finset.univ.filter fun p : m × m ↦ b p.1 < b p.2 ∧ c p.1 < c p.2)
    (fun p ↦ Finset.mem_filter_univ p) fun p ↦ ((d p.1 * (d p.2)⁻¹ : Rˣ) : R)).symm

omit [LinearOrder α] [LinearOrder β] in
/-- Left multiplication by a unipotent matrix has determinant `1` on every stable space of
matrices. -/
private theorem det_mulLeft_restrict_eq_one {K : Type*} [Field K] {M : Matrix m m K}
    (hM : IsNilpotent (M - 1)) {J : Submodule K (Matrix m m K)}
    (hJ : ∀ X ∈ J, LinearMap.mulLeft K M X ∈ J) :
    ((LinearMap.mulLeft K M).restrict hJ).det = 1 := by
  have hJ' (X) (hX : X ∈ J) : LinearMap.mulLeft K (M - 1) X ∈ J := by
    simpa [Matrix.sub_mul] using sub_mem (hJ X hX) hX
  refine LinearMap.det_eq_one_of_isNilpotent_sub_one ?_
  have h : (LinearMap.mulLeft K M).restrict hJ - 1 = (LinearMap.mulLeft K (M - 1)).restrict hJ' :=
    LinearMap.ext fun X ↦ Subtype.ext (by simp [Matrix.sub_mul])
  rw [h]
  exact Module.End.isNilpotent.restrict _ ((LinearMap.isNilpotent_mulLeft_iff K _).2 hM)

/-- Left multiplication by a matrix that is block upper unitriangular for both `b` and `c` preserves
the matrices that are strictly block upper triangular for both. -/
private theorem mul_mem_strictBlockTriangularSubmodule_inf {b : m → α} {c : m → β}
    {g : GL m R} (hg : g ∈ unitriangularSubgroup b R ⊓ unitriangularSubgroup c R) {X : Matrix m m R}
    (hX : X ∈ strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c) :
    g.val * X ∈ strictBlockTriangularSubmodule R b ⊓ strictBlockTriangularSubmodule R c :=
  ⟨mem_strictBlockTriangularSubmodule.2 <|
      ((mem_unitriangularSubgroup _).1 hg.1).blockTriangular.mul_strictBlockTriangular
        (mem_strictBlockTriangularSubmodule.1 hX.1),
    mem_strictBlockTriangularSubmodule.2 <|
      ((mem_unitriangularSubgroup _).1 hg.2).blockTriangular.mul_strictBlockTriangular
        (mem_strictBlockTriangularSubmodule.1 hX.2)⟩

end Determinant

omit [DecidableEq m] in
/-- If `g p * g p.swap = 1` for all `p`, then the product of `g` over the pairs in increasing order
for `b`, times that for `c`, is the square of the product over the pairs in increasing order for
both. Indeed the pairs that are ordered differently by `b` and `c` cancel. -/
private theorem prod_mul_prod_eq_sq {G : Type*} [CommGroup G] {b : m → α} {c : m → β}
    (hb : Function.Injective b) (hc : Function.Injective c) (g : m × m → G)
    (hg : ∀ p, g p * g p.swap = 1) :
    (∏ p with b p.1 < b p.2, g p) * ∏ p with c p.1 < c p.2, g p =
      (∏ p with b p.1 < b p.2 ∧ c p.1 < c p.2, g p) ^ 2 := by
  have h₁ := Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun p : m × m ↦ b p.1 < b p.2) (fun p ↦ c p.1 < c p.2) g
  have h₂ := Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun p : m × m ↦ c p.1 < c p.2) (fun p ↦ b p.1 < b p.2) g
  simp only [Finset.filter_filter] at h₁ h₂
  have h₃ : (∏ p with b p.1 < b p.2 ∧ ¬ c p.1 < c p.2, g p) *
      ∏ p with c p.1 < c p.2 ∧ ¬ b p.1 < b p.2, g p = 1 := by
    have h : ∏ p : m × m with c p.1 < c p.2 ∧ ¬ b p.1 < b p.2, g p =
        ∏ p : m × m with b p.1 < b p.2 ∧ ¬ c p.1 < c p.2, g p.swap := by
      refine Finset.prod_equiv (Equiv.prodComm m m) (fun p ↦ ?_) fun _ _ ↦ rfl
      have h₁ := hb.eq_iff (a := p.1) (b := p.2)
      have h₂ := hc.eq_iff (a := p.1) (b := p.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap, not_lt]
      grind
    rw [h, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p _ ↦ hg p
  rw [← h₁, ← h₂, mul_mul_mul_comm, h₃, mul_one, sq]
  simp only [and_comm]

section Modulus

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {b : m → α} {c : m → β}

private theorem sub_one_mem {g : GL m F} (hg : g ∈ unitriangularSubgroup b F) :
    g.val - 1 ∈ strictBlockTriangularSubmodule F b := by
  simpa using (unitriangularHomeomorph F b ⟨g, hg⟩).property

/-- The coordinate `u ↦ u - 1` on the matrices that are block upper unitriangular for two rankings
`b` and `c`, in a subgroup `P` of `GL m F`. -/
private def infUnitriangularHomeomorph {P : Subgroup (GL m F)} {U : Subgroup P}
    (hU : ∀ x : P, x ∈ U ↔ (x : GL m F) ∈ unitriangularSubgroup b F ⊓ unitriangularSubgroup c F)
    (hP : unitriangularSubgroup b F ⊓ unitriangularSubgroup c F ≤ P) :
    U ≃ₜ ↥(strictBlockTriangularSubmodule F b ⊓ strictBlockTriangularSubmodule F c) where
  toFun u := ⟨(u : GL m F).val - 1, sub_one_mem ((hU u).1 u.property).1,
    sub_one_mem ((hU u).1 u.property).2⟩
  invFun X :=
    have h : ((unitriangularHomeomorph F b).symm ⟨X, X.property.1⟩ : GL m F) ∈
        unitriangularSubgroup b F ⊓ unitriangularSubgroup c F :=
      ⟨Subtype.property _, by
        rw [show ((unitriangularHomeomorph F b).symm ⟨X, X.property.1⟩ : GL m F) =
          (unitriangularHomeomorph F c).symm ⟨X, X.property.2⟩ from Units.ext (by simp)]
        exact Subtype.property _⟩
    ⟨⟨_, hP h⟩, (hU _).2 h⟩
  left_inv u := Subtype.ext <| Subtype.ext <| Units.ext <| by simp
  right_inv X := Subtype.ext <| by simp
  continuous_toFun := ((Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).sub continuous_const).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.comp
    ((unitriangularHomeomorph F b).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _))).subtype_mk _).subtype_mk _

/-- **The conjugation modulus of `N ∩ N'` at a diagonal matrix.** Let `N` be the group of upper
unitriangular matrices, let `N'` be the group of block upper unitriangular matrices for a second
ranking `c` of the indices, and let `U` be the subgroup `N ∩ N'` of a group `P` of invertible
matrices. Then conjugation by `diag(d)` scales Haar measure on `U` by `|∏ dᵢ / dⱼ|`, for the product
over the pairs with `i < j` and `c i < c j`. -/
theorem conjModulus_of_mem_iff_unitriangular {m : Type*} [Fintype m] [LinearOrder m] {c : m → β}
    {P : Subgroup (GL m F)} {U : Subgroup P} [NonarchimedeanGroup U] [WeaklyLocallyCompactSpace U]
    (hU : ∀ x : P, x ∈ U ↔
      (x : GL m F) ∈ unitriangularSubgroup (id : m → m) F ⊓ unitriangularSubgroup c F)
    (hP : unitriangularSubgroup (id : m → m) F ⊓ unitriangularSubgroup c F ≤ P) (d : m → Fˣ)
    {n : Subgroup.normalizer (U : Set P)}
    (hn : ((n : P) : GL m F) = GeneralLinearGroup.diagonal d) :
    U.conjModulus n = normalizedAbsoluteValue F
      ((∏ p : m × m with p.1 < p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Fˣ) : F) := by
  let J := strictBlockTriangularSubmodule F (id : m → m) ⊓ strictBlockTriangularSubmodule F c
  let e : U ≃ₜ J := infUnitriangularHomeomorph hU hP
  have he (u : U) : (e u : Matrix m m F) = (u : GL m F).val - 1 := rfl
  let T (u : U) : J →ₗ[F] J :=
    (LinearMap.mulLeft F (u : GL m F).val).restrict fun _ hX ↦
      mul_mem_strictBlockTriangularSubmodule_inf ((hU u).1 u.property) hX
  let f : J →ₗ[F] J := (LinearMap.mulLeftRight F ((GeneralLinearGroup.diagonal d).val,
    (GeneralLinearGroup.diagonal d)⁻¹.val)).restrict fun X hX ↦
      ⟨mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by
          rw [LinearMap.mulLeftRight_apply, coe_diagGL_mul_mul_inv_apply,
            mem_strictBlockTriangularSubmodule.1 hX.1 h, mul_zero, zero_mul],
        mem_strictBlockTriangularSubmodule.2 fun i j h ↦ by
          rw [LinearMap.mulLeftRight_apply, coe_diagGL_mul_mul_inv_apply,
            mem_strictBlockTriangularSubmodule.1 hX.2 h, mul_zero, zero_mul]⟩
  have hf (X : J) (i j) : (f X).val i j = d i * X.val i j * ↑(d j)⁻¹ :=
    coe_diagGL_mul_mul_inv_apply d X i j
  borelize ↥U
  have h : mulEquivHaarChar (U.normalizerConj n) = distribHaarChar F
      (∏ p : m × m with p.1 < p.2 ∧ c p.1 < c p.2, d p.1 * (d p.2)⁻¹ : Fˣ) := by
    refine mulEquivHaarChar_eq_distribHaarChar_of_forall_mul e T (fun u ↦ ?_) (fun u v ↦ ?_)
      (det_eq_prod_of_forall_apply_eq d hf) fun u ↦ ?_
    · exact det_mulLeft_restrict_eq_one (IsUpperUnitriangular.isNilpotent_sub_one
        (UpperUnitriangularGroup.mem_iff.1 <|
          (unitriangularSubgroup_eq_upperUnitriangularGroup strictMono_id).le
            ((hU u).1 u.property).1)) _
    · refine Subtype.ext ?_
      have h : (T u (e v)).val = (u : GL m F).val * ((v : GL m F).val - 1) := rfl
      rw [he, Submodule.coe_add, h, he]
      simp [Matrix.mul_sub]
    · refine Subtype.ext ?_
      have h₁ : (f (e u)).val = (GeneralLinearGroup.diagonal d).val * ((u : GL m F).val - 1) *
        (GeneralLinearGroup.diagonal d)⁻¹.val := rfl
      rw [he, h₁, ← hn, Subgroup.coe_normalizerConj_apply]
      simp [Matrix.mul_sub, Matrix.sub_mul, -coe_units_inv]
  rw [← Subgroup.conjHaarChar_eq_mulEquivHaarChar, Subgroup.conjHaarChar_eq_conjModulus,
    distribHaarChar_eq_normalizedAbsoluteValue] at h
  exact_mod_cast h

end Modulus

/-- **The identity of roots for a Weyl group element.** The modulus character of the upper
triangular matrices at `diag(d)`, times its value at `diag(d ∘ w)`, is the square of the product of
the `dᵢ / dⱼ` over the pairs with `i < j` and `w⁻¹ i < w⁻¹ j`. -/
theorem borelModulusChar_mul_borelModulusChar_comp_perm {G : Type*} [CommGroup G] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (d : Fin n → G) :
    borelModulusChar (MonoidHom.id G) d * borelModulusChar (MonoidHom.id G) (d ∘ w) =
      (∏ p : Fin n × Fin n with p.1 < p.2 ∧ w.symm p.1 < w.symm p.2, d p.1 * (d p.2)⁻¹) ^ 2 := by
  have h := prod_mul_prod_eq_sq (b := id) (c := w.symm) Function.injective_id w.symm.injective
    (fun p ↦ d p.1 * (d p.2)⁻¹) fun p ↦ by simp
  refine .trans ?_ h
  rw [borelModulusChar_apply, borelModulusChar_apply]
  refine congrArg₂ _ rfl (Finset.prod_equiv (w.prodCongr w) (fun p ↦ ?_) fun p _ ↦ rfl)
  simp

end TauCeti
