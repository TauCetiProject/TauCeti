/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Real dual spaces for scattering diagrams

A Kontsevich–Soibelman space identifies the ambient vector space with the real characters
of a degree lattice, compatibly with the integral dual lattice. Evaluating at a degree gives
the real normal that coorients a wall. The cutoff functional determines a point on the positive
side of every hyperplane indexed by a nonzero allowed degree.
For a finite free degree group, an integral lattice indexed by its dual determines such a model.

Nested kernels of degree normals give a positive integral relation between the two
degrees. This identifies supported rays from wall directions and allows labels with
the same supporting hyperplane to be compared.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §2,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Space.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Ray.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Space.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original authors: Claude, Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : (N →+ ℤ) →+ V}

/-- A model of the real dual of a degree group, with its compatible integral dual lattice. -/
@[ext]
structure KSSpace (h : Toric.IsIntegralLattice i) where
  /-- Real-linear evaluation as a character of the degree group. -/
  evaluation : V ≃ₗ[ℝ] (N →+ ℝ)
  /-- On lattice points, evaluation agrees with the integral character. -/
  evaluation_lattice (m : N →+ ℤ) (n : N) : evaluation (i m) n = (m n : ℝ)

namespace KSSpace

attribute [simp] evaluation_lattice

variable {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The real normal given by evaluation at a degree. -/
def normal (n : N) : V →ₗ[ℝ] ℝ where
  toFun x := s.evaluation x n
  map_add' x y := by simp
  map_smul' r x := by simp

/-- A degree normal evaluates the ambient character at that degree. -/
@[simp]
theorem normal_apply (n : N) (x : V) : s.normal n x = s.evaluation x n :=
  (rfl)

/-- A degree normal is the real extension of integral evaluation at that degree. -/
theorem normal_eq_realCharacter (n : N) :
    s.normal n = h.realCharacter (AddMonoidHom.eval n) :=
  h.eq_realCharacter (s.evaluation_lattice · n)

/-- Evaluating the ambient character at a degree agrees with real extension of integral
evaluation at that degree. -/
theorem evaluation_apply_eq_realCharacter (x : V) (n : N) :
    s.evaluation x n = h.realCharacter (AddMonoidHom.eval n) x := by
  rw [← s.normal_apply, s.normal_eq_realCharacter]

/-- An integral dual lattice of a finite free degree group determines a real dual model. -/
def ofLattice [Module.Free ℤ N] [Module.Finite ℤ N]
    (h : Toric.IsIntegralLattice i) : KSSpace h := by
  letI := h.finiteDimensional
  let ev : N ≃+ ((N →+ ℤ) →+ ℤ) := AddEquiv.ofBijective AddMonoidHom.eval (by
    constructor
    · intro a b hab
      apply (Module.evalEquiv ℤ N).injective
      ext φ
      exact DFunLike.congr_fun hab φ.toAddMonoidHom
    · intro φ
      let ψ : Module.Dual ℤ (Module.Dual ℤ N) :=
        φ.toIntLinearMap.comp (addMonoidHomLequivInt ℤ).symm.toLinearMap
      refine ⟨(Module.evalEquiv ℤ N).symm ψ, AddMonoidHom.ext fun m => ?_⟩
      exact Module.apply_evalEquiv_symm_apply ℤ N m.toIntLinearMap ψ)
  let f : V →ₗ[ℝ] (N →+ ℝ) :=
    { toFun := fun x =>
        { toFun := fun n => h.realCharacter (ev n) x
          map_zero' := by simp
          map_add' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun m n => h.realCharacter_apply _ _⟩
  · intro x y hxy
    apply (Module.evalEquiv ℝ V).injective
    apply h.dual.isBaseChange.algHom_ext
    intro m
    obtain ⟨n, rfl⟩ := ev.surjective m
    exact DFunLike.congr_fun hxy n
  · intro φ
    obtain ⟨x, hx⟩ := h.exists_realCharacter_apply_eq (φ.comp ev.symm.toAddMonoidHom)
    exact ⟨x, AddMonoidHom.ext fun n => (hx (ev n)).trans (by simp)⟩

/-- The point corresponding to the cutoff functional, viewed as a real character. -/
def degreePoint (d : PositiveDegrees N) : V :=
  s.evaluation.symm ((Int.castAddHom ℝ).comp d.degree)

/-- The cutoff functional evaluates each degree at its integer weight. -/
@[simp]
theorem evaluation_degreePoint (d : PositiveDegrees N) (n : N) :
    s.evaluation (s.degreePoint d) n = (d.degree n : ℝ) := by
  simp [degreePoint]

/-- Every nonzero allowed degree has strictly positive evaluation at the degree point. -/
theorem normal_degreePoint_pos (d : PositiveDegrees N) {n : N}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) : 0 < s.normal n (s.degreePoint d) := by
  simpa only [normal_apply, evaluation_degreePoint] using
    (Int.cast_pos.mpr (d.degree_pos hn hn0) : (0 : ℝ) < d.degree n)

/-- The degree point evaluates positively on every retained nonzero degree. -/
theorem evaluation_degreePoint_pos (d : PositiveDegrees N) (k : ℕ) :
    ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation (s.degreePoint d) n := fun n hn => by
  simpa only [normal_apply] using s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2

/-- The negated degree point evaluates negatively on every retained nonzero degree. -/
theorem evaluation_neg_degreePoint_neg (d : PositiveDegrees N) (k : ℕ) :
    ∀ n ∈ d.cutoff k \ {0}, s.evaluation (-s.degreePoint d) n < 0 := fun n hn => by
  simpa only [map_neg, AddMonoidHom.neg_apply, neg_lt_zero] using
    s.evaluation_degreePoint_pos d k n hn

/-- Every nonzero allowed degree defines a nonzero normal. -/
theorem normal_ne_zero (d : PositiveDegrees N) {n : N}
    (hn : n ∈ d.monoid) (hn0 : n ≠ 0) : s.normal n ≠ 0 := by
  intro he
  simpa only [he, LinearMap.zero_apply, lt_self_iff_false] using s.normal_degreePoint_pos d hn hn0

/-- The zero degree has the zero normal. -/
@[simp]
theorem normal_zero : s.normal 0 = 0 := LinearMap.ext fun _ => by simp

@[simp] theorem normal_add (m n : N) : s.normal (m + n) = s.normal m + s.normal n :=
  LinearMap.ext fun _ => by simp

@[simp] theorem normal_neg (n : N) : s.normal (-n) = -s.normal n :=
  LinearMap.ext fun _ => by simp

@[simp] theorem normal_sub (m n : N) : s.normal (m - n) = s.normal m - s.normal n :=
  LinearMap.ext fun _ => by simp

@[simp] theorem normal_nsmul (k : ℕ) (n : N) : s.normal (k • n) = k • s.normal n :=
  LinearMap.ext fun _ => by simp

@[simp] theorem normal_zsmul (k : ℤ) (n : N) : s.normal (k • n) = k • s.normal n :=
  LinearMap.ext fun _ => by simp

/-- A degree whose real normal vanishes is torsion in the degree group. -/
theorem exists_pos_nsmul_eq_zero_of_normal_eq_zero {n : N} (hn : s.normal n = 0) :
    ∃ k : ℕ, 0 < k ∧ k • n = 0 := by
  have htmul : (1 : ℚ) ⊗ₜ[ℤ] n = 0 := by
    by_contra hne
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hne
    let φ : N →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp
      (f.toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ N 1).toAddMonoidHom)
    have he := LinearMap.congr_fun hn (s.evaluation.symm φ)
    apply hf
    simpa [φ] using he
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ N 1)).mp htmul
  have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero c.property
  refine ⟨(c : ℤ).natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
  have hnat : ((c : ℤ).natAbs : ℤ) • n = 0 := by
    rcases Int.natAbs_eq (c : ℤ) with hpos | hneg
    · exact hpos ▸ hc
    · exact neg_eq_zero.mp (by rw [← neg_smul, ← hneg]; exact hc)
  simpa only [natCast_zsmul] using hnat

/-- In a degree group with unique division, a degree with zero normal is zero. -/
@[simp]
theorem normal_eq_zero_iff [HasUniqueDiv N] {n : N} : s.normal n = 0 ↔ n = 0 := by
  refine ⟨fun hn => ?_, fun hn => hn ▸ s.normal_zero⟩
  obtain ⟨k, hk, hkn⟩ := s.exists_pos_nsmul_eq_zero_of_normal_eq_zero hn
  exact HasUniqueDiv.nsmul_right_injective hk.ne' (hkn.trans (smul_zero k).symm)

/-- A torsion-free degree group carrying a KS space is finitely generated over `ℤ`. -/
theorem finite (s : KSSpace h) [HasUniqueDiv N] : Module.Finite ℤ N := by
  let _ := h.free
  let _ := h.finite
  let ev : N →ₗ[ℤ] Module.Dual ℤ (N →+ ℤ) :=
    { toFun := fun n => (AddMonoidHom.eval n).toIntLinearMap
      map_add' := fun a b => LinearMap.ext fun m => by simp
      map_smul' := fun r a => LinearMap.ext fun m => by simp }
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun n hn => by
    apply s.normal_eq_zero_iff.mp
    rw [s.normal_eq_realCharacter]
    have hev : AddMonoidHom.eval n = 0 := AddMonoidHom.ext fun m => LinearMap.congr_fun hn m
    rw [hev, map_zero]
  exact Module.Finite.equiv (LinearEquiv.ofInjective ev hinj).symm

/-- A torsion-free degree group carrying a KS space is free over `ℤ`. -/
theorem free (s : KSSpace h) [HasUniqueDiv N] : Module.Free ℤ N := by
  have := s.finite
  exact Module.free_of_finite_type_torsion_free'

/-- Two allowed degrees whose normals have nested kernels, with the second nonzero, have equal
positive natural multiples. -/
theorem exists_nsmul_eq_nsmul_of_ker_normal_le (d : PositiveDegrees N)
    {n m : N} (hn : n ∈ d.monoid) (hm : m ∈ d.monoid) (hm0 : m ≠ 0)
    (hker : LinearMap.ker (s.normal n) ≤ LinearMap.ker (s.normal m)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • m = b • n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (s.normal_degreePoint_pos d hm hm0).ne' (hker (by simp [s.normal_zero]))
  have hdn := d.degree_pos hn hn0
  have hdm := d.degree_pos hm hm0
  have hzero : s.normal ((d.degree n).toNat • m - (d.degree m).toNat • n) = 0 := by
    ext θ
    have hmul := Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker (s.degreePoint d) θ
    have hn' : ((d.degree n).toNat : ℝ) = d.degree n := by exact_mod_cast Int.toNat_of_nonneg hdn.le
    have hm' : ((d.degree m).toNat : ℝ) = d.degree m := by exact_mod_cast Int.toNat_of_nonneg hdm.le
    simp only [normal_sub, normal_nsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      normal_apply, nsmul_eq_mul, hn', hm', LinearMap.zero_apply]
    simp only [normal_apply, evaluation_degreePoint] at hmul
    exact sub_eq_zero.mpr hmul
  obtain ⟨t, ht, htx⟩ := s.exists_pos_nsmul_eq_zero_of_normal_eq_zero hzero
  refine ⟨t * (d.degree n).toNat, t * (d.degree m).toNat,
    Nat.mul_pos ht (by omega), Nat.mul_pos ht (by omega), ?_⟩
  rw [mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub]
  exact htx

end KSSpace

end TauCeti
