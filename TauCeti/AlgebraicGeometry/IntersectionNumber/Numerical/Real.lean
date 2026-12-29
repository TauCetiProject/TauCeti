/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.RealPicard
public import TauCeti.AlgebraicGeometry.IntersectionNumber.RealDegree
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectionFormula
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Multilinear.BaseChange
import TauCeti.LinearAlgebra.Multilinear.Finsupp

/-!
# Numerical intersection numbers of real classes

Let `X` be a proper scheme over a field `k` and `ι` a finite type with `dim X ≤ |ι|`. The numerical
intersection number `(∏ᵢ aᵢ)_X` is additive in each class `aᵢ` of `Pic(X)`, so it extends uniquely
to an `ℝ`-multilinear form on `Pic(X) ⊗ ℝ`, the *real intersection form*
`realEulerIntersectionForm`.

A real class is often given by a finite formal combination `ω = ∑ t_a [a]` of line-bundle classes,
an element of `LineBundleClass X →₀ ℝ`. On these the multilinear expansion
`∑_{a} (∏ᵢ ωᵢ(aᵢ)) (∏ᵢ aᵢ)_X`, `formalEulerIntersectionForm`, is defined on every scheme over `k`.
On a proper scheme with `dim X ≤ |ι|` it is the value of the real intersection form at the classes
of the `ωᵢ`, and so depends only on these classes. It is an expansion over all tuples `a`, not
only the diagonal ones: if `(a²) = (b²) = 0` and `(a · b) = 1` on a surface, then `[a] + [b]` has
self-intersection `2`.

Both are symmetric, invariant under extension of the ground field, and satisfy the projection
formula for finite flat morphisms. The form on formal combinations satisfies it also for dominant
morphisms of integral schemes. On a curve the form on formal combinations is the real-linear
extension of the degree.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.formalEulerIntersectionForm`: the form on formal
  combinations, with the formula `formalEulerIntersectionForm_apply`, and the self-intersections
  `formalEulerIntersectionForm_apply_add_self` of a sum and
  `formalEulerIntersectionForm_single_add_single` of a combination of two classes.
* `TauCeti.AlgebraicGeometry.LineBundleClass.realEulerIntersectionForm`: the form on
  `Pic(X) ⊗ ℝ`, with its value `realEulerIntersectionForm_tmul` at pure tensors.
* `TauCeti.AlgebraicGeometry.LineBundleClass.realEulerIntersectionForm_formalToRealPicard`: the
  comparison of the two.
* `formalEulerIntersectionForm_eq_of_formalToRealPicard_eq`: the form on formal combinations
  depends only on the real classes.
* `formalEulerIntersectionForm_mapDomain_pullback_of_isIso`: invariance under isomorphisms over `k`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.realEulerIntersectionForm_pullback_of_isPullback`:
  extension of the ground field.
* `TauCeti.AlgebraicGeometry.LineBundleClass.realEulerIntersectionForm_pullback_eq_finrank_mul`: the
  projection formula for finite flat morphisms.
* `formalEulerIntersectionForm_mapDomain_pullback_eq_topologicalDegree_mul`: the projection formula
  for dominant morphisms of integral schemes.
* `formalEulerIntersectionForm_mapDomain_pullback_eq_formalIntersectionNumber`: the form with one
  argument on a curve is the degree.

## References

* [The Stacks Project, Lemma 33.45.5, Tag 0BER](https://stacks.math.columbia.edu/tag/0BER).
* N.-B. Dang and C. Favre, *Spectral interpretations of dynamical degrees and applications*, Ann. of
  Math. 194 (2021), Section 1.3, for real classes as polarizations.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))]

/-! ### Formal combinations -/

/-- The **numerical intersection form on formal real combinations** of line-bundle classes: the
multilinear extension `∑_{a} (∏ᵢ ωᵢ(aᵢ)) (∏ᵢ aᵢ)_X` of the numerical intersection number. For `X`
proper over `k` of dimension at most `|ι|` it depends only on the classes of the `ωᵢ` in
`Pic(X) ⊗ ℝ`; see
`TauCeti.AlgebraicGeometry.LineBundleClass.realEulerIntersectionForm_formalToRealPicard`. -/
def formalEulerIntersectionForm : (ι → LineBundleClass X →₀ ℝ) →ₘₗ[ℝ] ℝ :=
  Finsupp.multilinearCombination ℝ fun a ↦ (eulerIntersectionNumber k a : ℝ)

/-- The form on formal combinations as a sum over the product of the supports. -/
theorem formalEulerIntersectionForm_apply [DecidableEq ι] (ω : ι → LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm k ω = ∑ a ∈ Fintype.piFinset fun i ↦ (ω i).support,
      (∏ i, ω i (a i)) * (eulerIntersectionNumber k a : ℝ) := by
  simp [formalEulerIntersectionForm, Finsupp.multilinearCombination_apply]

/-- At multiples of single line bundles the form is the numerical intersection number times the
product of the coefficients. -/
@[simp]
theorem formalEulerIntersectionForm_single (a : ι → LineBundleClass X) (t : ι → ℝ) :
    formalEulerIntersectionForm k (fun i ↦ .single (a i) (t i)) =
      (∏ i, t i) * (eulerIntersectionNumber k a : ℝ) := by
  simp [formalEulerIntersectionForm]

/-- **Symmetry.** Reindexing the family does not change the form on formal combinations. -/
theorem formalEulerIntersectionForm_comp_equiv (ω : ι → LineBundleClass X →₀ ℝ) (e : κ ≃ ι) :
    formalEulerIntersectionForm k (fun i ↦ ω (e i)) = formalEulerIntersectionForm k ω := by
  simp [formalEulerIntersectionForm, Finsupp.multilinearCombination_comp_equiv]

/-- For `m + n = r`, the form in `m` copies and then `n` copies of `ω` is the form in `r` copies of
`ω`. -/
theorem formalEulerIntersectionForm_sumElim_const {m n r : ℕ} (h : m + n = r)
    (ω : LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm k (Sum.elim (fun _ : Fin m ↦ ω) fun _ : Fin n ↦ ω) =
      formalEulerIntersectionForm k fun _ : Fin r ↦ ω := by
  subst h
  rw [← formalEulerIntersectionForm_comp_equiv k (fun _ ↦ ω) finSumFinEquiv]
  congr 1
  funext x
  rcases x with _ | _ <;> rfl

/-- An isomorphism over `k` preserves the form on formal combinations. -/
@[simp]
theorem formalEulerIntersectionForm_mapDomain_pullback_of_isIso {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [IsIso f] [f.IsOver (Spec (.of k))]
    (ω : ι → LineBundleClass Y →₀ ℝ) :
    formalEulerIntersectionForm k (fun i ↦ (ω i).mapDomain (pullback f)) =
      formalEulerIntersectionForm k ω := by
  simp [formalEulerIntersectionForm, Finsupp.multilinearCombination_mapDomain,
    eulerIntersectionNumber_pullback_of_isIso k f]

/-- If pullback along `f` multiplies all numerical intersection numbers by `c`, it multiplies the
form on formal combinations by `c`. -/
theorem formalEulerIntersectionForm_mapDomain_pullback_eq_mul {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) {c : ℝ}
    (h : ∀ a : ι → LineBundleClass Y,
      (eulerIntersectionNumber k (fun i ↦ pullback f (a i)) : ℝ) = c * eulerIntersectionNumber k a)
    (ω : ι → LineBundleClass Y →₀ ℝ) :
    formalEulerIntersectionForm k (fun i ↦ (ω i).mapDomain (pullback f)) =
      c * formalEulerIntersectionForm k ω := by
  classical
  rw [formalEulerIntersectionForm, Finsupp.multilinearCombination_mapDomain,
    Finsupp.multilinearCombination_apply, formalEulerIntersectionForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h, smul_eq_mul, mul_left_comm]

/-- On a proper scheme, the form in more variables than the dimension of `X` is zero. -/
theorem formalEulerIntersectionForm_eq_zero_of_lt [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X < Fintype.card ι) (ω : ι → LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm k ω = 0 := by
  classical
  simp [formalEulerIntersectionForm_apply, eulerIntersectionNumber_eq_zero_of_lt k hX]

/-- The self-intersection of a sum `ω + η` of two formal combinations is
`(ω²) + 2 (ω · η) + (η²)`. -/
theorem formalEulerIntersectionForm_apply_add_self (ω η : LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ ω + η) =
      formalEulerIntersectionForm k ![ω, ω] + 2 * formalEulerIntersectionForm k ![ω, η] +
        formalEulerIntersectionForm k ![η, η] := by
  have hsymm : LinearMap.BilinForm.IsSymm (formalEulerIntersectionForm k (X := X)).toBilinMap :=
    MultilinearMap.isSymm_toBilinMap fun x y ↦
      (congrArg _ (Matrix.cons_cons_comp_swap_zero_one x y ![]).symm).trans
        (formalEulerIntersectionForm_comp_equiv k ![x, y] (Equiv.swap 0 1))
  have hc : (fun _ : Fin 2 ↦ ω + η) = ![ω + η, ω + η] := by
    rw [Matrix.vec_single_eq_const, Matrix.vecCons_const]
  rw [hc, add_right_comm]
  simpa only [MultilinearMap.toBilinMap_apply] using hsymm.apply_add_self ω η

/-- The self-intersection of `s [a] + t [b]` is `s² (a²) + 2 s t (a · b) + t² (b²)`. -/
theorem formalEulerIntersectionForm_single_add_single (a b : LineBundleClass X) (s t : ℝ) :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a s + .single b t) =
      s ^ 2 * eulerIntersectionNumber k ![a, a] + 2 * s * t * eulerIntersectionNumber k ![a, b] +
        t ^ 2 * eulerIntersectionNumber k ![b, b] := by
  have h (c d : LineBundleClass X) (p q : ℝ) :
      formalEulerIntersectionForm k ![.single c p, .single d q] =
        p * q * eulerIntersectionNumber k ![c, d] := by
    have hcd : ![Finsupp.single c p, .single d q] = fun i ↦ .single (![c, d] i) (![p, q] i) :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [hcd, formalEulerIntersectionForm_single]
    simp
  rw [formalEulerIntersectionForm_apply_add_self, h, h, h]
  ring

/-- **Degrees on curves.** Let `i : C ⟶ Z` be a morphism from a scheme over `k` which is separated
with Noetherian underlying space of dimension at most one, for instance a closed immersion of a
proper curve. The form with one argument on `C`, at the restriction of a formal combination `ω` on
`Z`, is the degree of `ω` along `i`. -/
theorem formalEulerIntersectionForm_mapDomain_pullback_eq_formalIntersectionNumber [Unique ι]
    {C Z : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsSeparated] [TopologicalSpace.NoetherianSpace C]
    (hC : topologicalKrullDim C ≤ 1) (i : C ⟶ Z) (ω : ι → LineBundleClass Z →₀ ℝ) :
    formalEulerIntersectionForm k (fun j ↦ (ω j).mapDomain (pullback i)) =
      formalIntersectionNumber k i (ω default) := by
  -- With one argument the form is linear, so it suffices to compare it at single line bundles.
  have h : (formalEulerIntersectionForm k).toLinearMap 0 (default : ι) ∘ₗ
      Finsupp.lmapDomain ℝ ℝ (pullback i) = formalIntersectionNumber k i := by
    refine Finsupp.lhom_ext fun a t ↦ ?_
    simp [Function.update_eq_const_of_subsingleton, ← Function.const_def,
      eulerIntersectionNumber_eq_eulerDegree k hC, intersectionNumber_def]
  rw [← h, show ω = fun _ ↦ ω default from funext fun j ↦ by rw [Subsingleton.elim j default]]
  simp [Function.update_eq_const_of_subsingleton, ← Function.const_def]

/-! ### Classes in `Pic(X) ⊗ ℝ` -/

section Real

variable [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ Fintype.card ι)

/-- The **real intersection form**: for `X` proper over `k` of dimension at most `|ι|`, the
`ℝ`-multilinear extension of the numerical intersection number to `Pic(X) ⊗ ℝ`. -/
def realEulerIntersectionForm : (ι → ℝ ⊗[ℤ] Additive (LineBundleClass X)) →ₘₗ[ℝ] ℝ :=
  ((Algebra.linearMap ℤ ℝ).compMultilinearMap (eulerIntersectionForm k hX)).liftBaseChange ℝ

/-- The real intersection form extends the numerical intersection number of line bundles. -/
@[simp]
theorem realEulerIntersectionForm_tmul (t : ι → ℝ) (a : ι → Additive (LineBundleClass X)) :
    realEulerIntersectionForm k hX (fun i ↦ t i ⊗ₜ a i) =
      (∏ i, t i) * (eulerIntersectionNumber k fun i ↦ (a i).toMul : ℝ) := by
  simp [realEulerIntersectionForm]

/-- The real intersection form at classes given by formal combinations is their multilinear
expansion. -/
@[simp]
theorem realEulerIntersectionForm_formalToRealPicard (ω : ι → LineBundleClass X →₀ ℝ) :
    realEulerIntersectionForm k hX (fun i ↦ X.formalToRealPicard (ω i)) =
      formalEulerIntersectionForm k ω := by
  have h : (realEulerIntersectionForm k hX).compLinearMap (fun _ ↦ X.formalToRealPicard) =
      formalEulerIntersectionForm k :=
    Finsupp.multilinearMap_ext fun a ↦ by simp
  exact congrArg (fun f ↦ f ω) h

include hX in
/-- **The form on formal combinations depends only on the real classes.** -/
theorem formalEulerIntersectionForm_eq_of_formalToRealPicard_eq {ω η : ι → LineBundleClass X →₀ ℝ}
    (h : ∀ i, X.formalToRealPicard (ω i) = X.formalToRealPicard (η i)) :
    formalEulerIntersectionForm k ω = formalEulerIntersectionForm k η := by
  rw [← realEulerIntersectionForm_formalToRealPicard k hX, funext h,
    realEulerIntersectionForm_formalToRealPicard]

/-- **Symmetry.** Reindexing the family does not change the real intersection form. -/
theorem realEulerIntersectionForm_comp_equiv (hX' : topologicalKrullDim X ≤ Fintype.card κ)
    (x : ι → ℝ ⊗[ℤ] Additive (LineBundleClass X)) (e : κ ≃ ι) :
    realEulerIntersectionForm k hX' (fun i ↦ x (e i)) = realEulerIntersectionForm k hX x := by
  choose ω hω using fun i ↦ X.formalToRealPicard_surjective (x i)
  obtain rfl := funext hω
  rw [realEulerIntersectionForm_formalToRealPicard k hX' fun i ↦ ω (e i),
    formalEulerIntersectionForm_comp_equiv, realEulerIntersectionForm_formalToRealPicard]

/-- The real intersection form in more variables than the dimension of `X` is zero. -/
theorem realEulerIntersectionForm_eq_zero_of_lt (h : topologicalKrullDim X < Fintype.card ι) :
    realEulerIntersectionForm k hX = 0 :=
  MultilinearMap.ext_one_tmul fun a ↦ by
    rw [realEulerIntersectionForm_tmul k hX (fun _ ↦ 1), eulerIntersectionNumber_eq_zero_of_lt k h]
    simp

end Real

/-! ### The projection formula for finite flat morphisms -/

section FiniteFlat

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
  [IrreducibleSpace Y] (hY : topologicalKrullDim Y ≤ Fintype.card ι) (f : X ⟶ Y) [IsFinite f]
  [Flat f] [f.IsOver (Spec (.of k))]

include hY in
/-- **The projection formula for finite flat morphisms**, for formal combinations: for `Y`
irreducible and proper over `k` of dimension at most `|ι|`, and `f : X ⟶ Y` finite flat over `k`,
pullback along `f` multiplies the form by the rank of `f` at any point. -/
theorem formalEulerIntersectionForm_mapDomain_pullback_eq_finrank_mul
    (ω : ι → LineBundleClass Y →₀ ℝ) (y : Y) :
    formalEulerIntersectionForm k (fun i ↦ (ω i).mapDomain (pullback f)) =
      f.finrank y * formalEulerIntersectionForm k ω :=
  formalEulerIntersectionForm_mapDomain_pullback_eq_mul k f
    (fun a ↦ mod_cast eulerIntersectionNumber_pullback_eq_finrank_mul k hY f a y) ω

/-- **The projection formula for finite flat morphisms**, for classes in `Pic(Y) ⊗ ℝ`: for `Y`
irreducible and proper over `k` of dimension at most `|ι|`, and `f : X ⟶ Y` finite flat over `k`,
pullback along `f` multiplies the real intersection form by the rank of `f` at any point. -/
theorem realEulerIntersectionForm_pullback_eq_finrank_mul [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (x : ι → ℝ ⊗[ℤ] Additive (LineBundleClass Y)) (y : Y) :
    realEulerIntersectionForm k hX (fun i ↦ f.picardPullbackLinearMap.baseChange ℝ (x i)) =
      f.finrank y * realEulerIntersectionForm k hY x := by
  choose ω hω using fun i ↦ Y.formalToRealPicard_surjective (x i)
  obtain rfl := funext hω
  simp_rw [← Scheme.Hom.formalToRealPicard_mapDomain_pullback]
  rw [realEulerIntersectionForm_formalToRealPicard,
    formalEulerIntersectionForm_mapDomain_pullback_eq_finrank_mul k hY f ω y,
    realEulerIntersectionForm_formalToRealPicard]

end FiniteFlat

/-- **The projection formula for dominant morphisms of integral schemes**, for formal combinations:
for `f : X ⟶ Y` a dominant morphism over `k` of integral schemes proper over `k`, with `X` of
dimension at most `|ι|`, pullback along `f` multiplies the form by the topological degree of `f`. -/
theorem formalEulerIntersectionForm_mapDomain_pullback_eq_topologicalDegree_mul {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of k))]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (ω : ι → LineBundleClass Y →₀ ℝ) :
    formalEulerIntersectionForm k (fun i ↦ (ω i).mapDomain (pullback f)) =
      f.toRationalMap.topologicalDegree * formalEulerIntersectionForm k ω :=
  formalEulerIntersectionForm_mapDomain_pullback_eq_mul k f (fun a ↦ by
    rw [eulerIntersectionNumber_pullback_eq_finrank_mul_of_isDominant k f hX,
      Scheme.Hom.topologicalDegree_toRationalMap]
    push_cast
    rfl) ω

/-! ### Extension of the ground field -/

section BaseChange

variable {k} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- **Extension of the ground field** preserves the form on formal combinations, on a quasi-compact
quasi-separated scheme. -/
theorem formalEulerIntersectionForm_mapDomain_pullback_of_isPullback [CompactSpace X]
    [QuasiSeparatedSpace X] (ω : ι → LineBundleClass X →₀ ℝ) :
    formalEulerIntersectionForm K (fun i ↦ (ω i).mapDomain (pullback g)) =
      formalEulerIntersectionForm k ω := by
  simp [formalEulerIntersectionForm, Finsupp.multilinearCombination_mapDomain,
    eulerIntersectionNumber_pullback_of_isPullback H]

include H in
/-- **Extension of the ground field** preserves the real intersection form. The bound on the
dimension of `Y` follows from that on `X`, by
`AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field`. -/
theorem realEulerIntersectionForm_pullback_of_isPullback [IsProper (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of K))] (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (hY : topologicalKrullDim Y ≤ Fintype.card ι)
    (x : ι → ℝ ⊗[ℤ] Additive (LineBundleClass X)) :
    realEulerIntersectionForm K hY (fun i ↦ g.picardPullbackLinearMap.baseChange ℝ (x i)) =
      realEulerIntersectionForm k hX x := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  choose ω hω using fun i ↦ X.formalToRealPicard_surjective (x i)
  obtain rfl := funext hω
  simp_rw [← Scheme.Hom.formalToRealPicard_mapDomain_pullback]
  rw [realEulerIntersectionForm_formalToRealPicard,
    formalEulerIntersectionForm_mapDomain_pullback_of_isPullback H,
    realEulerIntersectionForm_formalToRealPicard]

end BaseChange

end TauCeti.AlgebraicGeometry.LineBundleClass
