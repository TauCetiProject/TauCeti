/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Analysis.Matrix.UnitaryGroup.Conjugacy
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Unitary matrices whose determinant is an `a`-th root of unity

For a natural number `a`, the unitary matrices `g` with `det g ^ a = 1` form a closed normal
subgroup `Matrix.UnitaryGroup.detPowKer n a` of `U(n)`. It is `SU(n)` for `a = 1` and all of `U(n)`
for `a = 0`. These groups contain `SU(n)`, so two of their elements are conjugate exactly when they
are conjugate in `GL_n(ℂ)`. If `M` is a semisimple element of `GL_n(ℂ)` with eigenvalues of modulus
one and `det M ^ a = 1`, then its conjugacy class in `GL_n(ℂ)` meets `detPowKer n a` in exactly one
conjugacy class of that group.

## Main definitions

* `Matrix.UnitaryGroup.detPowKer`: the closed subgroup `{g | det g ^ a = 1}` of `U(n)`.
* `Matrix.UnitaryGroup.detPowKerConjClass`: the conjugacy class in `detPowKer n a` of a semisimple
  matrix with eigenvalues of modulus one and determinant an `a`-th root of unity.

## Main results

* `Matrix.UnitaryGroup.detPowKer_le_detPowKer_iff`: for nonempty `n`, the inclusions between these
  groups are the divisibilities between the exponents.
* `Matrix.UnitaryGroup.isConj_toUnits_coe_iff`: conjugacy in `detPowKer n a` is conjugacy in
  `GL_n(ℂ)`.
* `Matrix.UnitaryGroup.existsUnique_conjClasses_detPowKer`: existence and uniqueness of the class
  `detPowKerConjClass`.
* `Matrix.UnitaryGroup.mk_eq_detPowKerConjClass_iff`: its elements are the elements of
  `detPowKer n a` that are conjugate to the given matrix in `GL_n(ℂ)`.
* `Matrix.UnitaryGroup.detPowKerConjClass_eq_detPowKerConjClass_iff`: two such classes agree exactly
  when the matrices have the same characteristic polynomial.

## References

* G. Boxer, F. Calegari, T. Gee, J. Newton, J. A. Thorne, *The Ramanujan and Sato–Tate conjectures
  for Bianchi modular forms*, §7.2 (Lemma 7.2.2, for `n = 2`).
-/

public section

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The closed subgroup of `U(n)` of the matrices `g` with `det g ^ a = 1`. For `a = 1` it is
`SU(n)`, and for `a = 0` it is all of `U(n)`. -/
noncomputable def detPowKer (a : ℕ) : ClosedSubgroup (unitaryGroup n ℂ) where
  toSubgroup := ((powMonoidHom a).comp detCircle).ker
  isClosed' := isClosed_singleton.preimage (continuous_detCircle.pow a)

theorem toSubgroup_detPowKer (a : ℕ) :
    (detPowKer n a).toSubgroup = ((powMonoidHom a).comp detCircle).ker :=
  (rfl)

/-- Membership in the underlying subgroup of `detPowKer n a`, the form carried by the elements of
the type `(detPowKer n a).toSubgroup`. -/
@[simp]
theorem mem_toSubgroup_detPowKer_iff {a : ℕ} {g : unitaryGroup n ℂ} :
    g ∈ (detPowKer n a).toSubgroup ↔ (g : Matrix n n ℂ).det ^ a = 1 := by
  rw [toSubgroup_detPowKer, MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply,
    ← coe_detCircle, ← Circle.coe_pow, Circle.coe_eq_one]

@[simp]
theorem mem_detPowKer_iff {a : ℕ} {g : unitaryGroup n ℂ} :
    g ∈ detPowKer n a ↔ (g : Matrix n n ℂ).det ^ a = 1 :=
  -- Membership in a closed subgroup is by definition membership in its underlying subgroup.
  mem_toSubgroup_detPowKer_iff

instance normal_toSubgroup_detPowKer (a : ℕ) : (detPowKer n a).toSubgroup.Normal := by
  rw [toSubgroup_detPowKer]
  infer_instance

/-- For the exponent `0` the determinant is unrestricted. -/
@[simp]
theorem toSubgroup_detPowKer_zero : (detPowKer n 0).toSubgroup = ⊤ := by
  ext g
  simp

/-- For the exponent `1` the group is `SU(n)`, as the kernel of the determinant. -/
@[simp]
theorem toSubgroup_detPowKer_one :
    (detPowKer n 1).toSubgroup = (detCircle : unitaryGroup n ℂ →* Circle).ker := by
  ext g
  rw [mem_toSubgroup_detPowKer_iff, pow_one, mem_ker_detCircle_iff]

/-- The groups `detPowKer n a` contain `SU(n)`. -/
theorem ker_detCircle_le_toSubgroup_detPowKer (a : ℕ) :
    (detCircle : unitaryGroup n ℂ →* Circle).ker ≤ (detPowKer n a).toSubgroup := fun g hg ↦ by
  rw [mem_toSubgroup_detPowKer_iff, mem_ker_detCircle_iff.mp hg, one_pow]

/-- If `a` divides `b`, then `detPowKer n a` is contained in `detPowKer n b`. -/
theorem detPowKer_le_of_dvd {a b : ℕ} (h : a ∣ b) : detPowKer n a ≤ detPowKer n b := by
  obtain ⟨c, rfl⟩ := h
  intro g hg
  rw [mem_detPowKer_iff] at hg ⊢
  rw [pow_mul, hg, one_pow]

/-- For a nonempty index type, `detPowKer n a` is contained in `detPowKer n b` exactly when `a`
divides `b`. -/
@[simp]
theorem detPowKer_le_detPowKer_iff [Nonempty n] {a b : ℕ} :
    detPowKer n a ≤ detPowKer n b ↔ a ∣ b := by
  refine ⟨fun h ↦ ?_, detPowKer_le_of_dvd⟩
  -- Test on a matrix whose determinant has order exactly `a`.
  obtain ⟨c, rfl⟩ := Circle.exists_orderOf_eq a
  obtain ⟨g, rfl⟩ := detCircle_surjective (n := n) c
  have hg := @h g
  simp only [mem_detPowKer_iff, ← coe_detCircle, ← Circle.coe_pow, Circle.coe_eq_one] at hg
  exact orderOf_dvd_of_pow_eq_one (hg (pow_orderOf_eq_one _))

/-- Two elements of `detPowKer n a` are conjugate in that group exactly when they are conjugate in
`GL_n(ℂ)`. -/
theorem isConj_toUnits_coe_iff {a : ℕ} {x y : (detPowKer n a).toSubgroup} :
    IsConj (Unitary.toUnits (x : unitaryGroup n ℂ)) (Unitary.toUnits (y : unitaryGroup n ℂ)) ↔
      IsConj x y :=
  isConj_toUnits_iff.trans
    (isConj_coe_iff_of_ker_detCircle_le (ker_detCircle_le_toSubgroup_detPowKer a))

/-- Let `M` be a semisimple element of `GL_n(ℂ)` whose eigenvalues have modulus one and whose
determinant satisfies `det M ^ a = 1`. The elements of `detPowKer n a` that are conjugate to `M` in
`GL_n(ℂ)` form exactly one conjugacy class of `detPowKer n a`. -/
theorem existsUnique_conjClasses_detPowKer {a : ℕ} {M : GL n ℂ}
    (hss : Module.End.IsSemisimple (M : Matrix n n ℂ).toLin')
    (hroots : ∀ μ ∈ (M : Matrix n n ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet : (M : Matrix n n ℂ).det ^ a = 1) :
    ∃! C : ConjClasses (detPowKer n a).toSubgroup, ∀ g : (detPowKer n a).toSubgroup,
      ConjClasses.mk g = C ↔ IsConj (Unitary.toUnits (g : unitaryGroup n ℂ)) M := by
  obtain ⟨g, hg⟩ := exists_isConj_toUnits_iff.mpr ⟨hss, hroots⟩
  have hgdet : (g : Matrix n n ℂ).det = (M : Matrix n n ℂ).det :=
    isConj_iff_eq.mp ((detMonoidHom.comp (Units.coeHom _)).map_isConj hg)
  let g' : (detPowKer n a).toSubgroup := ⟨g, mem_toSubgroup_detPowKer_iff.mpr (hgdet ▸ hdet)⟩
  have key (h : (detPowKer n a).toSubgroup) :
      ConjClasses.mk h = ConjClasses.mk g' ↔
        IsConj (Unitary.toUnits (h : unitaryGroup n ℂ)) M := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, ← isConj_toUnits_coe_iff]
    exact ⟨fun hh ↦ hh.trans hg, fun hh ↦ hh.trans hg.symm⟩
  exact ⟨ConjClasses.mk g', key, fun C hC ↦ ((hC g').mpr hg).symm⟩

/-- Let `M` be a semisimple element of `GL_n(ℂ)` whose eigenvalues have modulus one and whose
determinant satisfies `det M ^ a = 1`. This is the conjugacy class of `detPowKer n a` consisting of
the elements conjugate to `M` in `GL_n(ℂ)`. -/
noncomputable def detPowKerConjClass {a : ℕ} {M : GL n ℂ}
    (hss : Module.End.IsSemisimple (M : Matrix n n ℂ).toLin')
    (hroots : ∀ μ ∈ (M : Matrix n n ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet : (M : Matrix n n ℂ).det ^ a = 1) : ConjClasses (detPowKer n a).toSubgroup :=
  (existsUnique_conjClasses_detPowKer hss hroots hdet).choose

section detPowKerConjClass

variable {a : ℕ} {M N : GL n ℂ} (hss : Module.End.IsSemisimple (M : Matrix n n ℂ).toLin')
  (hroots : ∀ μ ∈ (M : Matrix n n ℂ).charpoly.roots, ‖μ‖ = 1)
  (hdet : (M : Matrix n n ℂ).det ^ a = 1)

/-- An element of `detPowKer n a` lies in the class of `M` exactly when it is conjugate to `M` in
`GL_n(ℂ)`. -/
theorem mk_eq_detPowKerConjClass_iff {g : (detPowKer n a).toSubgroup} :
    ConjClasses.mk g = detPowKerConjClass hss hroots hdet ↔
      IsConj (Unitary.toUnits (g : unitaryGroup n ℂ)) M :=
  (existsUnique_conjClasses_detPowKer hss hroots hdet).choose_spec.1 g

/-- An element of `detPowKer n a` lies in the class of `M` exactly when it has the characteristic
polynomial of `M`. -/
theorem mk_eq_detPowKerConjClass_iff_charpoly_eq {g : (detPowKer n a).toSubgroup} :
    ConjClasses.mk g = detPowKerConjClass hss hroots hdet ↔
      ((g : unitaryGroup n ℂ) : Matrix n n ℂ).charpoly = (M : Matrix n n ℂ).charpoly := by
  rw [mk_eq_detPowKerConjClass_iff, isConj_toUnits_iff_charpoly_eq hss]

/-- The classes of two matrices in `detPowKer n a` agree exactly when the matrices have the same
characteristic polynomial. -/
theorem detPowKerConjClass_eq_detPowKerConjClass_iff
    (hss' : Module.End.IsSemisimple (N : Matrix n n ℂ).toLin')
    (hroots' : ∀ μ ∈ (N : Matrix n n ℂ).charpoly.roots, ‖μ‖ = 1)
    (hdet' : (N : Matrix n n ℂ).det ^ a = 1) :
    detPowKerConjClass hss hroots hdet = detPowKerConjClass hss' hroots' hdet' ↔
      (M : Matrix n n ℂ).charpoly = (N : Matrix n n ℂ).charpoly := by
  obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (detPowKerConjClass hss hroots hdet)
  rw [← (mk_eq_detPowKerConjClass_iff_charpoly_eq hss hroots hdet).mp hg, ← hg,
    mk_eq_detPowKerConjClass_iff_charpoly_eq]

end detPowKerConjClass

end Matrix.UnitaryGroup
