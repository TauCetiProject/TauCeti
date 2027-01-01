/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant

/-!
# The Kottwitz homomorphism of `PGL_n`

Let `v` be a `ℤᵐ⁰`-valued valuation of a commutative ring `R`. The order of the determinant of a
scalar matrix of size `n` is divisible by `n`, so the Kottwitz homomorphism `b ↦ ord (det b)` of
`GL_n(R)` induces a homomorphism from `PGL_n(R)` to `ℤ / n`. When `R` is the completion of the
maximal unramified extension of a local field this is the Kottwitz homomorphism of `PGL_n`, whose
algebraic fundamental group is `ℤ / n`.

## Main definitions

* `Matrix.ProjGenLinGroup.kottwitzHom v`: the homomorphism which sends the class of `b` to the order
  of `det b` modulo `n`.

## Main results

* `Matrix.ProjGenLinGroup.kottwitzHom_mk_eq_kottwitzHom_mk_iff`: the classes of two matrices have
  the same Kottwitz invariant exactly when the orders of their determinants are congruent modulo
  `n`.
* `Matrix.ProjGenLinGroup.mk_mem_ker_kottwitzHom_iff` and
  `Matrix.ProjGenLinGroup.map_mk_range_map_le_ker_kottwitzHom`: the kernel of the homomorphism,
  which contains the image of every `GL_n(S)` for a ring `S` on which `v` is at most `1`.
* `Matrix.ProjGenLinGroup.kottwitzHom_surjective`: over a field, the homomorphism is surjective in
  positive rank if `v` is surjective.
* `Matrix.ProjGenLinGroup.exists_map_scalar_eq_of_mem_ker`: a scalar matrix in the kernel of the
  Kottwitz homomorphism of `GL_n` comes from a unit of the ring `O` of integers. So it lies in the
  image of every subgroup of `GL_n(O)` which contains the scalar matrices
  (`Matrix.ProjGenLinGroup.ker_mk_inf_ker_kottwitzHom_le_map`).
-/

public section

open scoped MatrixGroups WithZero

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

namespace ProjGenLinGroup

/-- The **Kottwitz homomorphism** of `PGL_n` for a `ℤᵐ⁰`-valued valuation: the additive order of the
determinant of a representative, modulo `n`. -/
def kottwitzHom (v : Valuation R ℤᵐ⁰) : PGL(ι, R) →* Multiplicative (ZMod (Fintype.card ι)) :=
  lift ((Int.castAddHom (ZMod (Fintype.card ι))).toMultiplicative.comp
    (GeneralLinearGroup.kottwitzHom v)) <| MonoidHom.ext fun u ↦ by
      apply Multiplicative.toAdd.injective
      simp [-GeneralLinearGroup.toAdd_kottwitzHom_apply,
        GeneralLinearGroup.toAdd_kottwitzHom_scalar]

/-- The Kottwitz homomorphism of `PGL_n` is induced by that of `GL_n`. -/
theorem kottwitzHom_comp_mk (v : Valuation R ℤᵐ⁰) :
    (kottwitzHom v).comp (mk (n := ι)) =
      (Int.castAddHom (ZMod (Fintype.card ι))).toMultiplicative.comp
        (GeneralLinearGroup.kottwitzHom v) :=
  lift_comp_mk _

/-- The Kottwitz homomorphism sends the class of `b` to the order of `det b` modulo `n`. -/
@[simp]
theorem toAdd_kottwitzHom_mk (v : Valuation R ℤᵐ⁰) (b : GL ι R) :
    (kottwitzHom v (mk b)).toAdd = (v.ord (b : Matrix ι ι R).det : ZMod (Fintype.card ι)) := by
  rw [← MonoidHom.comp_apply, kottwitzHom_comp_mk, MonoidHom.comp_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Int.coe_castAddHom,
    GeneralLinearGroup.toAdd_kottwitzHom_apply]

variable {v : Valuation R ℤᵐ⁰}

/-- The classes of two matrices have the same Kottwitz invariant exactly when the orders of their
determinants are congruent modulo `n`. -/
theorem kottwitzHom_mk_eq_kottwitzHom_mk_iff {b c : GL ι R} :
    kottwitzHom v (mk b) = kottwitzHom v (mk c) ↔
      v.ord (b : Matrix ι ι R).det ≡ v.ord (c : Matrix ι ι R).det [ZMOD Fintype.card ι] := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_kottwitzHom_mk, toAdd_kottwitzHom_mk,
    ZMod.intCast_eq_intCast_iff]

/-- The class of `b` lies in the kernel of the Kottwitz homomorphism if and only if `n` divides the
order of `det b`. -/
theorem mk_mem_ker_kottwitzHom_iff {b : GL ι R} :
    mk b ∈ (kottwitzHom v).ker ↔ (Fintype.card ι : ℤ) ∣ v.ord (b : Matrix ι ι R).det := by
  rw [MonoidHom.mem_ker, ← toAdd_eq_zero, toAdd_kottwitzHom_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- If `v` is at most `1` on the image of `f : S →+* R`, the image of `GL_n(S)` in `PGL_n(R)` lies
in the kernel of the Kottwitz homomorphism. -/
theorem map_mk_range_map_le_ker_kottwitzHom {S : Type*} [CommRing S] {f : S →+* R}
    (hf : ∀ x, v (f x) ≤ 1) :
    (GeneralLinearGroup.map (n := ι) f).range.map mk ≤ (kottwitzHom v).ker := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mk_mem_ker_kottwitzHom_iff, GeneralLinearGroup.mem_ker_kottwitzHom_iff.1
    (GeneralLinearGroup.range_map_le_ker_kottwitzHom hf hg)]
  exact dvd_zero _

/-- If `σ` preserves `v`, it preserves the Kottwitz homomorphism of `PGL_n`. -/
theorem kottwitzHom_map {σ : R →+* R} (hv : ∀ x, v (σ x) = v x) (b : PGL(ι, R)) :
    kottwitzHom v (map σ b) = kottwitzHom v b := by
  induction b using induction_on with | mk b
  rw [map_mk, kottwitzHom_mk_eq_kottwitzHom_mk_iff, ← GeneralLinearGroup.toAdd_kottwitzHom_apply,
    GeneralLinearGroup.kottwitzHom_map hv, GeneralLinearGroup.toAdd_kottwitzHom_apply]

/-- A scalar matrix in the kernel of the Kottwitz homomorphism of `GL_n` is the scalar matrix of a
unit of the ring `O` of integers of `v`. -/
theorem exists_map_scalar_eq_of_mem_ker {O : Type*} [CommRing O] [Algebra O R] (hv : v.Integers O)
    {z : GL ι R} (hz : z ∈ (mk (n := ι) (R := R)).ker)
    (hz' : z ∈ (GeneralLinearGroup.kottwitzHom v).ker) :
    ∃ a : Oˣ, GeneralLinearGroup.map (algebraMap O R) (GeneralLinearGroup.scalar ι a) = z := by
  rw [ker_mk, GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, Subsingleton.elim _ _⟩
  rw [MonoidHom.mem_ker, ← toAdd_eq_zero, GeneralLinearGroup.toAdd_kottwitzHom_scalar,
    mul_eq_zero, Nat.cast_eq_zero, or_iff_right Fintype.card_ne_zero] at hz'
  have hu : v (u : R) = 1 := by
    rw [v.valuation_eq_exp_neg_ord (u.isUnit.map v).ne_zero, hz', neg_zero, WithZero.exp_zero]
  obtain ⟨a, ha⟩ := hv.exists_of_le_one hu.le
  refine ⟨(hv.isUnit_of_one (ha ▸ u.isUnit) (ha ▸ hu)).unit, ?_⟩
  rw [GeneralLinearGroup.map_scalar]
  exact congrArg _ (Units.ext (by simpa using ha))

/-- Let `O` be the ring of integers of `v`. If a subgroup `J` of `GL_n(O)` contains the scalar
matrices, its image in `GL_n(R)` contains all scalar matrices with trivial Kottwitz invariant. -/
theorem ker_mk_inf_ker_kottwitzHom_le_map {O : Type*} [CommRing O] [Algebra O R]
    (hv : v.Integers O) {J : Subgroup (GL ι O)} (hJ : Subgroup.center (GL ι O) ≤ J) :
    (mk (n := ι) (R := R)).ker ⊓ (GeneralLinearGroup.kottwitzHom v).ker ≤
      J.map (GeneralLinearGroup.map (algebraMap O R)) := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨a, rfl⟩ := exists_map_scalar_eq_of_mem_ker hv hz hz'
  rw [GeneralLinearGroup.center_eq_range_scalar] at hJ
  exact Subgroup.mem_map_of_mem _ (hJ ⟨a, rfl⟩)

/-- Over a field, in positive rank the Kottwitz homomorphism of `PGL_n` is surjective, if the
valuation is. -/
theorem kottwitzHom_surjective [Nonempty ι] {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰}
    (hv : Function.Surjective v) : Function.Surjective (kottwitzHom (ι := ι) v) := fun m ↦ by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective m.toAdd
  obtain ⟨c, hc⟩ := MonoidHom.TwistedConjClasses.kottwitzInvariant_surjective (ι := ι)
    (σ := .id K) (fun _ ↦ rfl) hv k
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  refine ⟨mk b, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_kottwitzHom_mk, ← hk, ← hc, MonoidHom.TwistedConjClasses.kottwitzInvariant_mk]

end ProjGenLinGroup

end Matrix
