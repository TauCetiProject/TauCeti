/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.StableRange
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Extend
public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# The class maps of principal congruence subgroups into relative `K₁`

Let `I` be an ideal of a commutative ring `A`, and write `GLₙ(A, I)` and `SLₙ(A, I)` for the
principal congruence subgroups of level `I`: the kernels of `GLₙ(A) → GLₙ(A ⧸ I)` and of
`SLₙ(A) → SLₙ(A ⧸ I)`. A matrix of `GLₙ(A, I)` has a class in `K₁(A, I) = GL_∞(A, I) / E_∞(A, I)`,
whose relative determinant is its determinant, and so a matrix of `SLₙ(A, I)` has a class in
`SK₁(A, I)`. This file packages these classes as homomorphisms

  `GLₙ(A, I) →* K₁(A, I)` and `SLₙ(A, I) →* SK₁(A, I)`.

They do not change under conjugation by matrices of `GLₙ(A)` and of `SLₙ(A)`, are compatible with
stabilization and natural in the pair `(A, I)`, and the second one kills the transvections
`eᵢⱼ(t)` with `t ∈ I`. If `A` has Bass stable range at most `s`, both are surjective for `n ≥ s`:
this is surjective stability for relative `K₁`
(`TauCeti.idealAlgebraicK1.exists_mk_of_eq_of_hasStableRangeLE`).

## Main definitions

* `TauCeti.idealAlgebraicK1.mkGL`: the class map `GLₙ(A, I) →* K₁(A, I)`.
* `TauCeti.idealAlgebraicK1.liftGL`: the homomorphism on `K₁(A, I)` induced by homomorphisms on
  `GLₙ(A, I)`, for `n ≥ m`, that are compatible with stabilization and invariant under conjugation
  by elementary matrices.
* `TauCeti.specialIdealAlgebraicK1.mkSL`: the class map `SLₙ(A, I) →* SK₁(A, I)`.

## Main results

* `TauCeti.idealAlgebraicK1.coe_det_mkGL`: the relative determinant of the class of a matrix.
* `TauCeti.idealAlgebraicK1.mkGL_eq_one_iff`, `TauCeti.specialIdealAlgebraicK1.mkSL_eq_one_iff`:
  a class is trivial exactly when the matrix is stably relative elementary.
* `TauCeti.idealAlgebraicK1.mkGL_mem_specialIdealAlgebraicK1_iff`: the class of a matrix of
  `GLₙ(A, I)` lies in `SK₁(A, I)` exactly when the matrix comes from `SLₙ(A, I)`.
* `TauCeti.idealAlgebraicK1.hom_ext_mkGL`: a homomorphism on `K₁(A, I)` is determined by its
  values at the classes of matrices.
* `TauCeti.specialIdealAlgebraicK1.mkSL_conjNormal`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_extendSLKer_castLEEmb`,
  `TauCeti.specialIdealAlgebraicK1.mkSL_transvectionKer`: the class map on `SLₙ(A, I)` is
  invariant under conjugation by `SLₙ(A)` and under stabilization, and kills transvections.
* `TauCeti.specialIdealAlgebraicK1.commutator_le_map_ker_mkSL`: the kernel of the class map on
  `SLₙ(A, I)` contains `⁅SLₙ(A), SLₙ(A, I)⁆`.
* `TauCeti.specialIdealAlgebraicK1.map_mkSL`: the class map on `SLₙ(A, I)` is natural in the pair
  `(A, I)`.
* `TauCeti.idealAlgebraicK1.mkGL_surjective`, `TauCeti.specialIdealAlgebraicK1.mkSL_surjective`:
  the class maps are surjective in size at least the stable range.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §5 and §7.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §2.
-/

public section

noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped MatrixGroups

namespace TauCeti

open StableGeneralLinearGroup

variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### The class map on `GLₙ(A, I)` -/

namespace idealAlgebraicK1

variable (n : ℕ) (I : Ideal A)

/-- **The class map** `GLₙ(A, I) →* K₁(A, I)` of the principal congruence subgroup of level `I`. -/
def mkGL : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →*
    idealAlgebraicK1 I.toTwoSided :=
  (mk I.toTwoSided).comp <| ((of A n).comp (Subgroup.subtype _)).codRestrict _ fun g ↦
    of_mem_congruenceSubgroup_toTwoSided_iff.2 g.property

variable {n I}

/-- The class of `g ∈ GLₙ(A, I)` is the class of its image in `GL_∞(A, I)`. -/
theorem mkGL_apply (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkGL n I g = mk I.toTwoSided
      ⟨of A n g, of_mem_congruenceSubgroup_toTwoSided_iff.2 g.property⟩ :=
  (rfl)

/-- A matrix of `GLₙ(A, I)` has trivial class exactly when it is stably relative elementary. -/
theorem mkGL_eq_one_iff {g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkGL n I g = 1 ↔ of A n g ∈ relativeElementarySubgroup I.toTwoSided := by
  rw [mkGL_apply, mk_eq_one_iff]

/-- The class of a matrix of `GLₙ(A, I)` in `K₁(A, I)` goes to its class in `K₁(A)`. -/
@[simp]
theorem toAlgebraicK1_mkGL (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    toAlgebraicK1 I.toTwoSided (mkGL n I g) = AlgebraicK1.mk A n g := by
  rw [mkGL_apply, toAlgebraicK1_mk, AlgebraicK1.mk_apply]

/-- The relative determinant of the class of a matrix of `GLₙ(A, I)` is its determinant. -/
@[simp]
theorem coe_det_mkGL (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (det I.toTwoSided (mkGL n I g) : Aˣ) = GeneralLinearGroup.det (g : GL (Fin n) A) := by
  rw [mkGL_apply, coe_det_mk_of]

/-- Conjugation by a matrix of `GLₙ(A)` does not change the class of a matrix of `GLₙ(A, I)`. -/
@[simp]
theorem mkGL_conjNormal (x : GL (Fin n) A)
    (g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkGL n I (MulAut.conjNormal x g) = mkGL n I g := by
  rw [mkGL_apply, mkGL_apply]
  exact (congrArg _ (Subtype.ext (by simp))).trans (mk_mul_mul_inv _ (of A n x))

/-- **Compatibility with stabilization**: a matrix of `GLₘ(A, I)` and its stabilization in
`GLₙ(A, I)` have the same class. -/
theorem mkGL_eq_of_coe_eq_stabilizeGL {m n : ℕ} (hmn : m ≤ n)
    {g : (GeneralLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker}
    {g' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    (h : (g' : GL (Fin n) A) = stabilizeGL A hmn g) : mkGL n I g' = mkGL m I g := by
  simp only [mkGL_apply, h, of_stabilizeGL]

/-- **Naturality of the class map**: for a ring homomorphism `f : A →+* B` carrying `I` into `J`,
the class of the image of `x ∈ GLₙ(A, I)` in `GLₙ(B, J)` is the image of the class of `x`. -/
theorem map_mkGL_of_coe_eq_map {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    {x : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    {y : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker}
    (hxy : (y : GL (Fin n) B) = GeneralLinearGroup.map f x) :
    map f h (mkGL n I x) = mkGL n J y := by
  rw [mkGL_apply, mkGL_apply, map_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp only [hxy, map_of, GeneralLinearGroup.map_eq_unitsMap, RingHom.toMonoidHom_eq_coe]

/-- **Surjective stability**: if `A` has Bass stable range at most `s` and `s ≤ n`, the class map
`GLₙ(A, I) →* K₁(A, I)` is surjective. -/
theorem mkGL_surjective {s : ℕ} (hA : HasStableRangeLE A s) (hs : s ≤ n) :
    Function.Surjective (mkGL n I) := fun x ↦
  have ⟨u, hu, hx⟩ := exists_mk_of_eq_of_hasStableRangeLE hA hs x
  ⟨⟨u, of_mem_congruenceSubgroup_toTwoSided_iff.1 hu⟩, by rw [mkGL_apply, hx]⟩

/-! ### Homomorphisms on `K₁(A, I)` from finite ranks -/

section LiftGL

variable {I : Ideal A} {m : ℕ} {C : Type*}

/-- Two homomorphisms on `K₁(A, I)` are equal as soon as they agree on the classes of the matrices
of `GLₙ(A, I)` for `n ≥ m`. -/
theorem hom_ext_mkGL [Monoid C] {φ ψ : idealAlgebraicK1 I.toTwoSided →* C}
    (h : ∀ k x, φ (mkGL (m + k) I x) = ψ (mkGL (m + k) I x)) : φ = ψ := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨n, u, hu, rfl⟩ := exists_mk_of x
  have hu' : stabilizeGL A (Nat.le_add_left n m) u ∈
      (GeneralLinearGroup.map (n := Fin (m + n)) (Ideal.Quotient.mk I)).ker :=
    of_mem_congruenceSubgroup_toTwoSided_iff.1 (by rwa [of_stabilizeGL])
  have := h n ⟨_, hu'⟩
  simpa only [mkGL_apply, of_stabilizeGL] using this

variable [Group C]
  (κ : ∀ k, (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker →* C)
  (hstab : ∀ k (x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker)
    (x' : (GeneralLinearGroup.map (n := Fin (m + (k + 1))) (Ideal.Quotient.mk I)).ker),
      (x' : GL (Fin (m + (k + 1))) A) = stabilizeGL A (Nat.le_succ (m + k)) x →
        κ (k + 1) x' = κ k x)
  (hconj : ∀ k, ∀ e ∈ TauCeti.elementarySubgroup (Fin (m + k)) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin (m + k)) A) = e * x * e⁻¹ → κ k x' = κ k x)

include hstab in
/-- The family is compatible with stabilization over several ranks. -/
private theorem eq_of_coe_eq_stabilizeGL {k l : ℕ} (hkl : k ≤ l)
    (x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker)
    (x' : (GeneralLinearGroup.map (n := Fin (m + l)) (Ideal.Quotient.mk I)).ker)
    (h : (x' : GL (Fin (m + l)) A) = stabilizeGL A (Nat.add_le_add_left hkl m) x) :
    κ l x' = κ k x := by
  induction l, hkl using Nat.le_induction with
  | base => exact congrArg _ (Subtype.ext (by simpa using h))
  | succ l hkl ih =>
    have hy : stabilizeGL A (Nat.add_le_add_left hkl m) x ∈
        (GeneralLinearGroup.map (n := Fin (m + l)) (Ideal.Quotient.mk I)).ker := by
      rw [← of_mem_congruenceSubgroup_toTwoSided_iff, of_stabilizeGL,
        of_mem_congruenceSubgroup_toTwoSided_iff]
      exact x.property
    rw [← ih ⟨_, hy⟩ rfl]
    exact hstab l _ _ (by rw [h, stabilizeGL_stabilizeGL])

/-- A matrix of `GL_∞(A, I)` comes from `GL_{m+k}(A, I)` for every large `k`. -/
private theorem exists_of_coe_eq (g : congruenceSubgroup I.toTwoSided) :
    ∃ N, ∀ k, N ≤ k → ∃ x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker,
      of A (m + k) x = g := by
  obtain ⟨n, u, hu⟩ := exists_of (g : StableGeneralLinearGroup A)
  refine ⟨n, fun k hk ↦ ⟨⟨stabilizeGL A (hk.trans (Nat.le_add_left k m)) u, ?_⟩, ?_⟩⟩
  · rw [← of_mem_congruenceSubgroup_toTwoSided_iff, of_stabilizeGL, hu]
    exact g.property
  · rw [of_stabilizeGL, hu]

include hstab in
/-- Matrices with the same image in `GL_∞(A)` have the same value. -/
private theorem eq_of_of_eq {k l : ℕ}
    {x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker}
    {y : (GeneralLinearGroup.map (n := Fin (m + l)) (Ideal.Quotient.mk I)).ker}
    (h : of A (m + k) x = of A (m + l) y) : κ k x = κ l y := by
  obtain ⟨N, hN⟩ := exists_of_coe_eq (m := m) (I := I)
    ⟨of A (m + k) x, of_mem_congruenceSubgroup_toTwoSided_iff.2 x.property⟩
  obtain ⟨z, hz⟩ := hN (max N (max k l)) (le_max_left _ _)
  rw [← eq_of_coe_eq_stabilizeGL κ hstab ((le_max_left k l).trans (le_max_right N _)) x z
      (of_injective _ (by rw [hz, of_stabilizeGL])),
    ← eq_of_coe_eq_stabilizeGL κ hstab ((le_max_right k l).trans (le_max_right N _)) y z
      (of_injective _ (by rw [hz, of_stabilizeGL]; exact h))]

/-- The homomorphism on `GL_∞(A, I)` given by a family compatible with stabilization. -/
private def stableLift : congruenceSubgroup I.toTwoSided →* C :=
  have h (g : congruenceSubgroup I.toTwoSided) := (exists_of_coe_eq (m := m) g).choose_spec _ le_rfl
  MonoidHom.mk' (fun g ↦ κ _ (h g).choose) fun g g' ↦ by
    obtain ⟨x, hx⟩ := (exists_of_coe_eq (m := m) g).choose_spec _ (le_max_left _
      (exists_of_coe_eq (m := m) g').choose)
    obtain ⟨y, hy⟩ := (exists_of_coe_eq (m := m) g').choose_spec _ (le_max_right
      (exists_of_coe_eq (m := m) g).choose _)
    rw [eq_of_of_eq κ hstab ((h g).choose_spec.trans hx.symm),
      eq_of_of_eq κ hstab ((h g').choose_spec.trans hy.symm), ← map_mul]
    exact eq_of_of_eq κ hstab ((h (g * g')).choose_spec.trans (by simp [hx, hy]))

/-- The homomorphism on `GL_∞(A, I)` is computed in any rank. -/
private theorem stableLift_eq {k : ℕ} (g : congruenceSubgroup I.toTwoSided)
    (x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker)
    (h : of A (m + k) x = g) : stableLift κ hstab g = κ k x :=
  eq_of_of_eq κ hstab
    (((exists_of_coe_eq (m := m) g).choose_spec _ le_rfl).choose_spec.trans h.symm)

include hconj in
/-- The homomorphism on `GL_∞(A, I)` kills `E_∞(A, I)`. -/
private theorem stableLift_eq_one (g : congruenceSubgroup I.toTwoSided)
    (hg : (g : StableGeneralLinearGroup A) ∈ relativeElementarySubgroup I.toTwoSided) :
    stableLift κ hstab g = 1 := by
  -- the matrices of the kernel, as a subgroup of `E_∞(A)`, are normal in `E_∞(A)`
  let K : Subgroup (StableGeneralLinearGroup.elementarySubgroup A) :=
    ((stableLift κ hstab).ker.map (Subgroup.subtype _)).comap (Subgroup.subtype _)
  have hK : K.Normal := ⟨fun x hx e ↦ by
    obtain ⟨g, hg, hgx⟩ := hx
    obtain ⟨n, u, hu, hue⟩ := mem_elementarySubgroup_iff.1 e.property
    obtain ⟨N, hN⟩ := exists_of_coe_eq (m := m) g
    obtain ⟨y, hy⟩ := hN (max N n) (le_max_left _ _)
    set v := stabilizeGL A ((le_max_right N n).trans (Nat.le_add_left _ m)) u
    have hv : v ∈ TauCeti.elementarySubgroup (Fin (m + max N n)) A :=
      map_stabilizeGL_elementarySubgroup_le _ (Subgroup.mem_map_of_mem _ hu)
    rw [Subgroup.subtype_apply, Subgroup.subtype_apply] at hgx
    refine ⟨MulAut.conjNormal (e : StableGeneralLinearGroup A) g, ?_, by simp [hgx]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, stableLift_eq κ hstab _
      ⟨v * (y : GL (Fin (m + max N n)) A) * v⁻¹, (MonoidHom.normal_ker _).conj_mem _ y.property v⟩
        (by simp [v, hy, hue, of_stabilizeGL]), hconj _ v hv y _ rfl,
      ← stableLift_eq κ hstab g y hy]
    exact hg⟩
  rw [relativeElementarySubgroup_eq_map_normalClosure] at hg
  obtain ⟨x, hx, hxg⟩ := hg
  have hle := Subgroup.normalClosure_le_normal (N := K)
      (s := (StableGeneralLinearGroup.elementarySubgroup A).subtype ⁻¹'
        {g | ∃ p, ∃ a ∈ I.toTwoSided, stableTransvection p a = g}) fun y hy ↦ by
    obtain ⟨p, a, ha, hp⟩ := hy
    have ha' : a ∈ I := Ideal.mem_toTwoSided.1 ha
    set N := p.val.1 + p.val.2 + 3
    have hi : p.val.1 < m + N := by omega
    have hj : p.val.2 < m + N := by omega
    have hij : (⟨p.val.1, hi⟩ : Fin (m + N)) ≠ ⟨p.val.2, hj⟩ := fun h ↦
      p.property (congrArg Fin.val h)
    set t : (GeneralLinearGroup.map (n := Fin (m + N)) (Ideal.Quotient.mk I)).ker :=
      ⟨transvectionUnit hij a, transvectionUnit_mem_ker_map_quotientMk hij ha'⟩
    have ht : of A (m + N) t = y := by
      rw [← stableTransvection_eq_of p a hi hj, hp, Subgroup.subtype_apply]
    refine ⟨⟨_, of_mem_congruenceSubgroup_toTwoSided_iff.2 t.property⟩, ?_, ht⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, stableLift_eq κ hstab _ t rfl]
    exact map_eq_one_of_coe_eq_transvectionUnit_of_three_le_card (by simp; omega) (hconj N) hij t
      rfl
  obtain ⟨g', hg', hgg'⟩ := hle hx
  rwa [show g = g' from Subtype.ext (hxg.symm.trans hgg'.symm)]

/-- **The universal property of `K₁(A, I)`** in terms of finite ranks: homomorphisms
`κ_k : GL_{m+k}(A, I) → C`, for all `k`, that are compatible with stabilization and invariant under
conjugation by elementary matrices induce a homomorphism `K₁(A, I) → C`. The value at the class of
a matrix is `TauCeti.idealAlgebraicK1.liftGL_mkGL`. -/
def liftGL : idealAlgebraicK1 I.toTwoSided →* C :=
  lift (stableLift κ hstab) (stableLift_eq_one κ hstab hconj)

/-- The homomorphism induced on `K₁(A, I)` takes the value `κ_k x` at the class of
`x ∈ GL_{m+k}(A, I)`. -/
@[simp]
theorem liftGL_mkGL {k : ℕ}
    (x : (GeneralLinearGroup.map (n := Fin (m + k)) (Ideal.Quotient.mk I)).ker) :
    liftGL κ hstab hconj (mkGL (m + k) I x) = κ k x := by
  rw [mkGL_apply, liftGL, lift_mk, stableLift_eq κ hstab _ x rfl]

end LiftGL

end idealAlgebraicK1

/-! ### The class map on `SLₙ(A, I)` -/

namespace specialIdealAlgebraicK1

variable (n : ℕ) (I : Ideal A)

/-- **The class map** `SLₙ(A, I) →* SK₁(A, I)` of the principal congruence subgroup of level `I`,
the restriction of `TauCeti.idealAlgebraicK1.mkGL`. -/
def mkSL : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →*
    specialIdealAlgebraicK1 I.toTwoSided :=
  ((idealAlgebraicK1.mkGL n I).comp (SpecialLinearGroup.kerMapToGL _)).codRestrict _ fun g ↦
    mem_specialIdealAlgebraicK1_iff.2 <| Subtype.ext <| by simp

variable {n I}

/-- The class of a matrix of `SLₙ(A, I)` in `K₁(A, I)` is its class as a matrix of
`GLₙ(A, I)`. -/
@[simp]
theorem coe_mkSL (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (mkSL n I g : idealAlgebraicK1 I.toTwoSided) =
      idealAlgebraicK1.mkGL n I (SpecialLinearGroup.kerMapToGL _ g) :=
  (rfl)

/-- A matrix of `SLₙ(A, I)` has trivial class exactly when it is stably relative elementary. -/
theorem mkSL_eq_one_iff {g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mkSL n I g = 1 ↔ of A n (SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin n) A)) ∈
      relativeElementarySubgroup I.toTwoSided := by
  rw [← OneMemClass.coe_eq_one, coe_mkSL, idealAlgebraicK1.mkGL_eq_one_iff,
    SpecialLinearGroup.coe_kerMapToGL]

/-- Conjugation by a matrix of `SLₙ(A)` does not change the class of a matrix of `SLₙ(A, I)`. -/
@[simp]
theorem mkSL_conjNormal (x : SpecialLinearGroup (Fin n) A)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mkSL n I (MulAut.conjNormal x g) = mkSL n I g := by
  refine Subtype.ext ?_
  rw [coe_mkSL, coe_mkSL]
  exact (congrArg _ (Subtype.ext (by simp))).trans
    (idealAlgebraicK1.mkGL_conjNormal (SpecialLinearGroup.toGL x) _)

variable (n I) in
/-- The commutators of matrices of `SLₙ(A)` with matrices of `SLₙ(A, I)` have trivial class in
`SK₁(A, I)`. -/
theorem commutator_le_map_ker_mkSL :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin n) A)),
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ ≤
        (mkSL n I).ker.map (Subgroup.subtype _) :=
  (mkSL n I).commutator_le_map_ker_of_conjNormal fun x _ g ↦ mkSL_conjNormal x g

/-- **Compatibility with stabilization**: a matrix of `SLₘ(A, I)` and its extension by the identity
in `SLₙ(A, I)` have the same class. -/
@[simp]
theorem mkSL_extendSLKer_castLEEmb {m n : ℕ} (hmn : m ≤ n)
    (g : (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    mkSL n I ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I) g) = mkSL m I g :=
  Subtype.ext <| idealAlgebraicK1.mkGL_eq_of_coe_eq_stabilizeGL hmn <| by
    rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_kerMapToGL,
      Function.Embedding.coe_extendSLKer, Function.Embedding.toGL_extendSL,
      Function.Embedding.extendGL_castLEEmb]

/-- The class map kills the transvections `eᵢⱼ(t)` with `t ∈ I`. -/
@[simp]
theorem mkSL_transvectionKer {i j : Fin n} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    mkSL n I (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  rw [mkSL_eq_one_iff, SpecialLinearGroup.coe_transvectionKer,
    toGL_transvection_eq_transvectionUnit]
  exact of_transvectionUnit_mem_relativeElementarySubgroup hij (Ideal.mem_toTwoSided.2 ht)

/-- **Naturality of the class map**: for a ring homomorphism `f : A →+* B` carrying `I` into `J`,
the class of the image of `x ∈ SLₙ(A, I)` in `SLₙ(B, J)` is the image of the class of `x`. -/
theorem map_mkSL_of_coe_eq_map {J : Ideal B} (f : A →+* B)
    (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    {x : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker}
    {y : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker}
    (hxy : (y : SpecialLinearGroup (Fin n) B) = SpecialLinearGroup.map f x) :
    map f h (mkSL n I x) = mkSL n J y := by
  refine Subtype.ext ?_
  rw [coe_map, coe_mkSL, coe_mkSL]
  refine idealAlgebraicK1.map_mkGL_of_coe_eq_map f h ?_
  rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_kerMapToGL, hxy,
    SpecialLinearGroup.toGL_map]

/-- **Naturality of the class map** `SLₙ(A, I) →* SK₁(A, I)` in the pair `(A, I)`. -/
@[simp]
theorem map_mkSL {J : Ideal B} (f : A →+* B) (h : I.toTwoSided ≤ J.toTwoSided.comap f)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    map f h (mkSL n I g) =
      mkSL n J (SpecialLinearGroup.kerMap f (Ideal.toTwoSided_le_comap_toTwoSided_iff.1 h) g) :=
  map_mkSL_of_coe_eq_map f h (SpecialLinearGroup.coe_kerMap ..)

/-- The class of a matrix of `GLₙ(A, I)` lies in `SK₁(A, I)` exactly when the matrix comes from
`SLₙ(A, I)`. -/
theorem _root_.TauCeti.idealAlgebraicK1.mkGL_mem_specialIdealAlgebraicK1_iff
    {g : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    idealAlgebraicK1.mkGL n I g ∈ specialIdealAlgebraicK1 I.toTwoSided ↔
      ∃ u, SpecialLinearGroup.kerMapToGL _ u = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ (mkSL n I u).property⟩
  have hdet : GeneralLinearGroup.det (g : GL (Fin n) A) = 1 := by
    rw [← idealAlgebraicK1.coe_det_mkGL, mem_specialIdealAlgebraicK1_iff.1 hg, OneMemClass.coe_one]
  obtain ⟨u, hu⟩ : (g : GL (Fin n) A) ∈ SpecialLinearGroup.toGL.range := by
    rwa [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact ⟨⟨u, SpecialLinearGroup.toGL_mem_ker_map_iff.1 (hu ▸ g.property)⟩,
    Subtype.ext ((SpecialLinearGroup.coe_kerMapToGL _ _).trans hu)⟩

/-- **Surjective stability for `SK₁`**: if `A` has Bass stable range at most `s` and `s ≤ n`, the
class map `SLₙ(A, I) →* SK₁(A, I)` is surjective. -/
theorem mkSL_surjective {s : ℕ} (hA : HasStableRangeLE A s) (hs : s ≤ n) :
    Function.Surjective (mkSL n I) := by
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := idealAlgebraicK1.mkGL_surjective hA hs x
  obtain ⟨u, rfl⟩ := idealAlgebraicK1.mkGL_mem_specialIdealAlgebraicK1_iff.1 hx
  exact ⟨u, Subtype.ext (coe_mkSL u)⟩

end specialIdealAlgebraicK1

end TauCeti
