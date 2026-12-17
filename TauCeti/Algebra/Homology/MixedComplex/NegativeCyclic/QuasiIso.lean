/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.Basic
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Quasi-isomorphism invariance of negative cyclic homology

A morphism `f : M ⟶ N` of mixed complexes of modules whose underlying `b`-chain map is a
quasi-isomorphism induces a quasi-isomorphism `CC⁻(f) : CC⁻(M) ⟶ CC⁻(N)` of negative cyclic
complexes (`TauCeti.MixedComplex.quasiIso_negativeCyclicMap`), hence isomorphisms
`HC⁻_n(M) ≅ HC⁻_n(N)` in every degree `n ∈ ℤ`.

Mixed complexes are unbounded in both directions, so there is no induction on the degree. The
argument runs along the complete `u`-adic filtration instead, one power of `u` at a time, and
uses that `CC⁻` is a product totalisation. A chain map of complexes of modules is a
quasi-isomorphism exactly when every relative cycle is a relative boundary
(`ChainComplex.moduleCat_quasiIso_iff`). Given a relative cycle `(x, y)` of `CC⁻(f)`, the
coefficients `(u_a, v_a)` of a relative boundary `(d u, f u + d v) = (x, y)` are found by
induction on `a`. The coefficient of `u ^ (a + 1)` asks that
`(x_{a + 1} - B u_a, y_{a + 1} - B v_a)` be the relative boundary of `(u_{a + 1}, v_{a + 1})` for
`f`, and the relations `b B + B b = 0` and `B² = 0` show that it is a relative cycle of `f`, so
`(u_{a + 1}, v_{a + 1})` exists because `f` is a quasi-isomorphism. The infinitely many choices
assemble into elements of `CC⁻` because its terms are products. The same argument fails for the
direct-sum totalisation `CC`, whose elements have finitely many nonzero coefficients.

## Main results

* `TauCeti.MixedComplex.quasiIso_negativeCyclicMap`: a quasi-isomorphism of mixed complexes of
  modules induces a quasi-isomorphism of negative cyclic complexes.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {R : Type u} [Ring R]

section Elements

variable (M : MixedComplex (ModuleCat.{v} R))

/-- Two elements of `CC⁻(M)_n` with the same coefficients are equal. -/
private lemma negativeCyclic_ext_apply {n : ℤ} {x y : M.negativeCyclic.X n}
    (h : ∀ a, M.negativeCyclicπ n a x = M.negativeCyclicπ n a y) : x = y :=
  (ConcreteCategory.bijective_of_isIso (ModuleCat.piIsoPi _).hom).1 (funext fun a ↦
    (ModuleCat.piIsoPi_hom_ker_subtype_apply _ a x).trans
      ((h a).trans (ModuleCat.piIsoPi_hom_ker_subtype_apply _ a y).symm))

/-- Every family of coefficients is that of an element of `CC⁻(M)_n`. -/
private lemma exists_negativeCyclicπ_eq {n : ℤ} (c : ∀ a : ℕ, M.complex.X (n + 2 * a)) :
    ∃ x : M.negativeCyclic.X n, ∀ a, M.negativeCyclicπ n a x = c a :=
  ⟨(ModuleCat.piIsoPi _).inv c, fun a ↦ ModuleCat.piIsoPi_inv_kernel_ι_apply _ a c⟩

/-- The `u ^ 0`-coefficient of the differential of `CC⁻(M)`, on elements. -/
private lemma negativeCyclicπ_zero_d_apply (n m : ℤ) (x : M.negativeCyclic.X n) :
    M.negativeCyclicπ m 0 (M.negativeCyclic.d n m x) =
      M.complex.d _ _ (M.negativeCyclicπ n 0 x) := by
  rw [← ConcreteCategory.comp_apply, negativeCyclic_d_π_zero, ConcreteCategory.comp_apply]

/-- The `u ^ (a + 1)`-coefficient of the differential of `CC⁻(M)`, on elements. -/
private lemma negativeCyclicπ_succ_d_apply (n m : ℤ) (a : ℕ) (x : M.negativeCyclic.X n) :
    M.negativeCyclicπ m (a + 1) (M.negativeCyclic.d n m x) =
      M.complex.d _ _ (M.negativeCyclicπ n (a + 1) x) + M.B _ _ (M.negativeCyclicπ n a x) := by
  rw [← ConcreteCategory.comp_apply, negativeCyclic_d_π_succ]
  simp

/-- `b B + B b = 0` on elements: for `j = i - 1`, `j' = i + 1` and `k = i`, `b (B z)` is
`-(B (b z))`. -/
private lemma d_B_apply {i j j' k : ℤ} (hj : j = i - 1) (hj' : j' = i + 1) (hk : k = i)
    (z : M.complex.X i) :
    M.complex.d j' k (M.B i j' z) = -M.B j k (M.complex.d i j z) := by
  have h := ConcreteCategory.congr_hom (M.d_B_add_B_d_of_eq hj hj' hk) z
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `B² = 0` on elements. -/
private lemma B_B_apply {i j k : ℤ} (z : M.complex.X i) : M.B j k (M.B i j z) = 0 := by
  rw [← ConcreteCategory.comp_apply, B_B]
  simp

end Elements

variable {M N : MixedComplex (ModuleCat.{v} R)} (f : M ⟶ N)

/-- A morphism of mixed complexes commutes with `B`, on elements. -/
private lemma B_hom_f_apply {i j : ℤ} (z : M.complex.X i) :
    N.B i j (f.hom.f i z) = f.hom.f j (M.B i j z) := by
  rw [← ConcreteCategory.comp_apply, Hom.comm_B, ConcreteCategory.comp_apply]

/-- The coefficients of `CC⁻(f)`, on elements. -/
private lemma negativeCyclicπ_negativeCyclicMap_f_apply (n : ℤ) (a : ℕ)
    (x : M.negativeCyclic.X n) :
    N.negativeCyclicπ n a ((negativeCyclicMap f).f n x) =
      f.hom.f (n + 2 * a) (M.negativeCyclicπ n a x) := by
  rw [← ConcreteCategory.comp_apply, negativeCyclicMap_f_π, ConcreteCategory.comp_apply]

/-- **The `u`-adic induction.** Let `f` be a quasi-isomorphism of mixed complexes of modules and
let `h = i + 1`, `i = j + 1`, `j = k + 1`. Let `x'_a ∈ M_{j + 2 a}` and `y'_a ∈ N_{i + 2 a}` be the
coefficients of a relative cycle of `CC⁻(f)`: `b x'_0 = 0`, `b x'_{a + 1} = -B x'_a`,
`b y'_0 = f x'_0` and `b y'_{a + 1} = f x'_{a + 1} - B y'_a`. Then there are `u_a ∈ M_{i + 2 a}`
and `v_a ∈ N_{h + 2 a}` with `b u_0 = x'_0`, `f u_0 + b v_0 = y'_0`,
`b u_{a + 1} + B u_a = x'_{a + 1}` and `f u_{a + 1} + b v_{a + 1} + B v_a = y'_{a + 1}`: the
coefficients of a relative boundary. -/
private lemma exists_coefficients_relative_boundary (hf : QuasiIso f.hom) {h i j k : ℤ}
    (hh : h = i + 1) (hi : i = j + 1) (hj : j = k + 1) (x' : ∀ a : ℕ, M.complex.X (j + 2 * a))
    (y' : ∀ a : ℕ, N.complex.X (i + 2 * a))
    (hx₀ : M.complex.d (j + 2 * (0 : ℕ)) (k + 2 * (0 : ℕ)) (x' 0) = 0)
    (hxs : ∀ a : ℕ, M.complex.d (j + 2 * (a + 1 : ℕ)) (k + 2 * (a + 1 : ℕ)) (x' (a + 1)) =
      -M.B (j + 2 * a) (k + 2 * (a + 1 : ℕ)) (x' a))
    (hy₀ : N.complex.d (i + 2 * (0 : ℕ)) (j + 2 * (0 : ℕ)) (y' 0) = f.hom.f _ (x' 0))
    (hys : ∀ a : ℕ, N.complex.d (i + 2 * (a + 1 : ℕ)) (j + 2 * (a + 1 : ℕ)) (y' (a + 1)) =
      f.hom.f _ (x' (a + 1)) - N.B (i + 2 * a) (j + 2 * (a + 1 : ℕ)) (y' a)) :
    ∃ (u : ∀ a : ℕ, M.complex.X (i + 2 * a)) (v : ∀ a : ℕ, N.complex.X (h + 2 * a)),
      (M.complex.d _ (j + 2 * (0 : ℕ)) (u 0) = x' 0 ∧
        f.hom.f _ (u 0) + N.complex.d _ _ (v 0) = y' 0) ∧
      ∀ a : ℕ, M.complex.d _ (j + 2 * (a + 1 : ℕ)) (u (a + 1)) + M.B _ _ (u a) = x' (a + 1) ∧
        f.hom.f _ (u (a + 1)) + N.complex.d _ _ (v (a + 1)) + N.B _ _ (v a) = y' (a + 1) := by
  have H := (ChainComplex.moduleCat_quasiIso_iff f.hom).1 hf
  -- The invariant `Q a` on a candidate pair `p = (u_a, v_a)`: the image under `B` of the
  -- relation defining it, which is what makes the next problem a relative cycle of `f`.
  let Q (a : ℕ) (p : M.complex.X (i + 2 * a) × N.complex.X (h + 2 * a)) : Prop :=
    M.B (j + 2 * a) (k + 2 * (a + 1 : ℕ)) (M.complex.d _ _ p.1) = M.B _ _ (x' a) ∧
      N.B (i + 2 * a) (j + 2 * (a + 1 : ℕ)) (N.complex.d _ _ p.2) =
        N.B _ _ (y' a) - N.B _ _ (f.hom.f _ p.1)
  -- The coefficient of `u ^ 0`.
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := H (h + 2 * (0 : ℕ)) _ _ (k + 2 * (0 : ℕ)) (by omega) (by omega)
    (by omega) (x' 0) hx₀ (y' 0) hy₀
  have hQ₀ : Q 0 (u₀, v₀) := ⟨by rw [hu₀], by rw [eq_sub_of_add_eq' hv₀, map_sub]⟩
  -- The coefficient of `u ^ (a + 1)`, given that of `u ^ a`: the pair
  -- `(x'_{a + 1} - B u_a, y'_{a + 1} - B v_a)` is a relative cycle of `f`.
  have hstep (a : ℕ) (p : M.complex.X (i + 2 * a) × N.complex.X (h + 2 * a)) (hp : Q a p) :
      ∃ q : M.complex.X (i + 2 * (a + 1 : ℕ)) × N.complex.X (h + 2 * (a + 1 : ℕ)), Q (a + 1) q ∧
        M.complex.d _ (j + 2 * (a + 1 : ℕ)) q.1 + M.B _ _ p.1 = x' (a + 1) ∧
          f.hom.f _ q.1 + N.complex.d _ _ q.2 + N.B _ _ p.2 = y' (a + 1) := by
    have hX : M.complex.d _ (k + 2 * (a + 1 : ℕ)) (x' (a + 1) - M.B (i + 2 * a) _ p.1) = 0 := by
      rw [map_sub, hxs, d_B_apply M (j := j + 2 * a) (by omega) (by omega) (by omega), hp.1,
        neg_sub_neg, sub_self]
    have hY : N.complex.d _ (j + 2 * (a + 1 : ℕ)) (y' (a + 1) - N.B (h + 2 * a) _ p.2) =
        f.hom.f _ (x' (a + 1) - M.B (i + 2 * a) _ p.1) := by
      rw [map_sub, hys, d_B_apply N (j := i + 2 * a) (by omega) (by omega) (by omega), hp.2,
        map_sub, B_hom_f_apply]
      abel
    obtain ⟨u, hu, v, hv⟩ := H (h + 2 * (a + 1 : ℕ)) (i + 2 * (a + 1 : ℕ)) _ _ (by omega)
      (by omega) (by omega) _ hX _ hY
    refine ⟨(u, v), ⟨?_, ?_⟩, eq_add_of_sub_eq hu.symm |>.symm, ?_⟩
    · rw [hu, map_sub, B_B_apply, sub_zero]
    · rw [eq_sub_of_add_eq' hv, map_sub, map_sub, B_B_apply, sub_zero]
    · rw [hv, sub_add_cancel]
  -- Make the choices once and for all, and assemble them by induction on `a`.
  choose next hnextQ hnext using hstep
  let s : ∀ a : ℕ, {p : M.complex.X (i + 2 * a) × N.complex.X (h + 2 * a) // Q a p} :=
    fun a ↦ Nat.rec ⟨(u₀, v₀), hQ₀⟩
      (fun a q ↦ ⟨next a q.val q.property, hnextQ a q.val q.property⟩) a
  exact ⟨fun a ↦ (s a).val.1, fun a ↦ (s a).val.2, ⟨hu₀, hv₀⟩,
    fun a ↦ hnext a (s a).val (s a).property⟩

/-- **Relative cycles of `CC⁻(f)` are relative boundaries.** If `f` is a quasi-isomorphism of
mixed complexes of modules, then for degrees `h = i + 1`, `i = j + 1`, `j = k + 1`, whenever
`x : CC⁻(M)_j` and `y : CC⁻(N)_i` satisfy `d x = 0` and `d y = CC⁻(f) x`, there are
`u : CC⁻(M)_i` and `v : CC⁻(N)_h` with `d u = x` and `CC⁻(f) u + d v = y`. -/
private lemma exists_negativeCyclic_d_eq_and_add_eq (hf : QuasiIso f.hom) {h i j k : ℤ}
    (hh : h = i + 1) (hi : i = j + 1) (hj : j = k + 1) (x : M.negativeCyclic.X j)
    (hx : M.negativeCyclic.d j k x = 0) (y : N.negativeCyclic.X i)
    (hy : N.negativeCyclic.d i j y = (negativeCyclicMap f).f j x) :
    ∃ u : M.negativeCyclic.X i, M.negativeCyclic.d i j u = x ∧
      ∃ v : N.negativeCyclic.X h, (negativeCyclicMap f).f i u + N.negativeCyclic.d h i v = y := by
  -- The coefficients of `x` and `y` satisfy the relations saying that `(x, y)` is a relative
  -- cycle, so they are those of a relative boundary.
  obtain ⟨u', v', ⟨hu₀, hv₀⟩, hs⟩ := exists_coefficients_relative_boundary f hf hh hi hj
    (fun a ↦ M.negativeCyclicπ j a x) (fun a ↦ N.negativeCyclicπ i a y)
    (by simpa only [negativeCyclicπ_zero_d_apply, map_zero] using
      congrArg (M.negativeCyclicπ k 0) hx)
    (fun a ↦ eq_neg_of_add_eq_zero_left (by
      simpa only [negativeCyclicπ_succ_d_apply, map_zero] using
        congrArg (M.negativeCyclicπ k (a + 1)) hx))
    (by simpa only [negativeCyclicπ_zero_d_apply, negativeCyclicπ_negativeCyclicMap_f_apply] using
      congrArg (N.negativeCyclicπ j 0) hy)
    (fun a ↦ eq_sub_of_add_eq (by
      simpa only [negativeCyclicπ_succ_d_apply, negativeCyclicπ_negativeCyclicMap_f_apply] using
        congrArg (N.negativeCyclicπ j (a + 1)) hy))
  -- Assemble the coefficients into elements of the products `CC⁻(M)_i` and `CC⁻(N)_h`.
  obtain ⟨u, hu⟩ := M.exists_negativeCyclicπ_eq u'
  obtain ⟨v, hv⟩ := N.exists_negativeCyclicπ_eq v'
  refine ⟨u, M.negativeCyclic_ext_apply fun a ↦ ?_, v, N.negativeCyclic_ext_apply fun a ↦ ?_⟩
  · rcases a with _ | a
    · rw [negativeCyclicπ_zero_d_apply, hu]
      exact hu₀
    · rw [negativeCyclicπ_succ_d_apply, hu, hu]
      exact (hs a).1
  · rcases a with _ | a
    · rw [map_add, negativeCyclicπ_negativeCyclicMap_f_apply, negativeCyclicπ_zero_d_apply, hu,
        hv]
      exact hv₀
    · rw [map_add, negativeCyclicπ_negativeCyclicMap_f_apply, negativeCyclicπ_succ_d_apply, hu,
        hv, hv, ← add_assoc]
      exact (hs a).2

/-- **Quasi-isomorphism invariance of negative cyclic homology.** A morphism of mixed complexes of
modules whose underlying `b`-chain map is a quasi-isomorphism induces a quasi-isomorphism
`CC⁻(M) ⟶ CC⁻(N)` of negative cyclic complexes, hence isomorphisms `HC⁻_n(M) ≅ HC⁻_n(N)` for
every `n ∈ ℤ`. -/
theorem quasiIso_negativeCyclicMap {f : M ⟶ N} (hf : quasiIso _ f) :
    QuasiIso (negativeCyclicMap f) :=
  (ChainComplex.moduleCat_quasiIso_iff _).2 fun _ _ _ _ hh hi hj x hx y hy ↦
    exists_negativeCyclic_d_eq_and_add_eq f ((mem_quasiIso_iff f).1 hf) hh hi hj x hx y hy

end MixedComplex

end TauCeti
