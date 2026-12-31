/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.WeilOperator
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex.Lefschetz.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Commutator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.AlmostKahler
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection

/-!
# The Kähler commutator on smooth forms

For an orthogonal almost complex structure with closed fundamental form and zero
Nijenhuis tensor, the commutator of exterior multiplication by the fundamental form
and the codifferential is `[L, d*] = dᶜ`, with `dᶜ = i (∂bar - ∂)`. This is a local identity.
The proof uses the local trace formula for the codifferential and holds for either orientation.
On a complex manifold the Nijenhuis hypothesis follows from `nijenhuis_ofComplexManifold`.
For functions, closedness alone gives coclosedness of the fundamental form by comparing
orthonormal frames related by `J`. The codifferential product rule then proves the identity
without any integrability hypothesis.

In an orthonormal basis `eᵢ`, parallelism of `J` gives
`dᶜ α = ∑ᵢ (J eᵢ)♭ ∧ ∇_{eᵢ} α` by conjugating the exterior derivative by the Weil operator.
The trace formula for `d*` gives the same sum for the commutator, since `L` is parallel and
`[L, ιᵥ]` is minus exterior multiplication by `(J v)♭`.

## Main results

The main results belong to `TauCeti.SmoothAlmostComplexStructure`.

* `codifferential_kahlerTwoForm_of_isClosed` proves coclosedness in every dimension.
* `neg_complexCodifferentialOrZero_lefschetz_zero` treats functions.
* `lefschetz_complexCodifferentialOrZero_sub_complexCodifferentialOrZero_lefschetz`
  treats every positive degree, including forms whose Lefschetz images exceed the dimension.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (6.4), p. 305.
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {J : SmoothAlmostComplexStructure I M} {k : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem apply_neg_apply (J : SmoothAlmostComplexStructure I M)
    (x : M) (w : TangentSpace I x) : J x (-J x w) = w :=
  (map_neg (J.toEndomorphism x) (J x w)).trans
    ((congrArg Neg.neg (J.apply_apply x w)).trans (_root_.neg_neg w))

-- Evaluate the pullback on parallel test fields.
private theorem covariantDerivative_comp_of_parallel
    (a b : SmoothForm I M ℝ k)
    (hb : ∀ (y : M) (w : Fin k → TangentSpace I y), b.val y w = a.val y (fun i ↦ J y (w i)))
    (x : M) (hp : cov.hom cov J.toEndomorphism x = 0)
    (u : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    cov.continuousAlternatingMap (Fin k) (trivial ℝ) b.val x u v =
      cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u (fun i ↦ J x (v i)) := by
  choose S hs hx hz using fun i ↦
    cov.exists_section_covariantDerivative_eq_zero x u (v i)
  let T (i : Fin k) (y : M) := J y (S i y)
  have ht (i) : MDiffAt (T% (T i)) x := J.mdifferentiableAt_apply (hs i)
  have htz (i) : cov (T i) x u = 0 := by
    unfold T
    rw [cov.covariantDerivative_clm_apply_of_hom_eq_zero cov
      (J.mdifferentiableAt_toEndomorphism x) (hs i) hp u, hz, map_zero]
  have he : v = fun i ↦ S i x := funext fun i ↦ (hx i).symm
  rw [he, cov.continuousAlternatingMap_apply_of_parallel (trivial ℝ)
    (b.mdifferentiableAt x) hs hz, trivial_apply]
  simp only [hb]
  have ha := cov.continuousAlternatingMap_apply_of_parallel (trivial ℝ)
    (a.mdifferentiableAt x) ht htz
  rw [trivial_apply] at ha
  exact ha.symm

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "lc" => leviCivitaConnection I M

private theorem mextDerivₗ_comp_neg_of_parallel
    (hJ : ∀ (x : M) (v w : TangentSpace I x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (a b : SmoothForm I M ℝ k)
    (hb : ∀ (y : M) (w : Fin k → TangentSpace I y), b.val y w = a.val y (fun i ↦ J y (w i)))
    (x : M) (hp : (lc).hom (lc) J.toEndomorphism x = 0)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin (k + 1) → TangentSpace I x) :
    (mextDerivₗ I k b).val x (fun j ↦ -J x (v j)) =
      (∑ i, wedgeCovector (J x (e i)) k
        ((lc).continuousAlternatingMap (Fin k) (trivial ℝ) a.val x (e i))) v := by
  have hinner (w z : TangentSpace I x) : ⟪w, -J x z⟫ = ⟪J x w, z⟫ := by
    rw [← hJ x w (-J x z), apply_neg_apply]
  rw [SmoothForm.mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection b x e,
    sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedgeCovector_apply_eq_sum, wedgeCovector_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hinner, covariantDerivative_comp_of_parallel a b hb x hp]
  have he : (fun t ↦ J x ((j.removeNth (fun z ↦ -J x (v z))) t)) = j.removeNth v := by
    funext t
    exact apply_neg_apply J x (v (j.succAbove t))
  rw [he]

namespace SmoothForm

variable {m : ℕ} (o : Manifold.Orientation I M (Fin m))

private theorem exists_codifferential_frame (a : SmoothForm I M ℝ (k + 1)) :
    ∃ b : SmoothForm I M ℝ k, complexCodifferentialOrZero o k (mapCoeff Complex.ofRealCLM a) =
      mapCoeff Complex.ofRealCLM b ∧ ∀ (x : M) {ι : Type} [Fintype ι]
      (e : OrthonormalBasis ι ℝ (TangentSpace I x)),
      b.val x = -∑ i, ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x
        (e i)).curryLeft (e i) := by
  by_cases h : k + 1 ≤ m
  · rw [complexCodifferentialOrZero_eq o (Nat.add_sub_of_le h),
      complexCodifferential_mapCoeff_ofRealCLM]
    exact ⟨_, rfl, fun x _ _ e ↦
      codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection o _ a x e⟩
  refine ⟨0, by rw [complexCodifferentialOrZero_eq_zero o (by omega), LinearMap.zero_apply,
    map_zero], ?_⟩
  intro x ι _ e
  have hm := (o.fact_finrank_tangentSpace x).out
  rw [Finset.sum_eq_zero, neg_zero]
  · simp
  · intro i _
    have hz := ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x
      (e i)).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega)
    ext
    rw [hz, ContinuousAlternatingMap.curryLeft_apply_apply, zero_apply, zero_apply]

end SmoothForm
end Real

namespace SmoothAlmostComplexStructure

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k : ℕ} (o : Manifold.Orientation I M (Fin m)) {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u v : TangentSpace I x), ⟪J x u, J x v⟫ = ⟪u, v⟫)
  (hc : (J.kahlerTwoForm hJ).IsClosed) (hN : J.nijenhuis = 0)

local notation "lc" => leviCivitaConnection I M

include hc

/-- On an almost Kähler manifold the fundamental form is coclosed, in either orientation.
The traces in the orthonormal frames `eᵢ` and `J eᵢ` cancel. -/
theorem codifferential_kahlerTwoForm_of_isClosed {l : ℕ} (h : 1 + 1 + l = m) :
    codifferential o h (J.kahlerTwoForm hJ) = 0 := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0] := by
    rw [Matrix.vec_single_eq_const]
    exact funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  rw [hv, Submodule.coe_zero, Pi.zero_apply, zero_apply]
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  have hj := J.mdifferentiableAt_toEndomorphism x
  have ha := (J.kahlerTwoForm hJ).mdifferentiableAt x
  have hp := Filter.Eventually.of_forall (f := nhds x) (J.kahlerTwoForm_apply_two hJ)
  have ht : (lc).torsion x = 0 := by rw [torsion_leviCivitaConnection_eq_zero, Pi.zero_apply]
  have hneg := hm.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero ht hj J.square_neg ha hp
    ((isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hc x)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ
      (TangentSpace I x)) :
      (codifferential o h (J.kahlerTwoForm hJ)).val x ![v 0] =
        -∑ i, ⟪(lc).hom (lc) J.toEndomorphism x (b i) (b i), v 0⟫ := by
    rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o h _ x b]
    exact congrArg Neg.neg <| Finset.sum_congr rfl fun i _ ↦
      hm.continuousAlternatingMap_apply_eq_inner_hom_apply hj ha hp (b i) (b i) (v 0)
  have hrot := hsum (e.map (J.tangentLinearIsometryEquiv hJ x))
  simp only [OrthonormalBasis.map_apply, tangentLinearIsometryEquiv_apply, hneg,
    inner_neg_left, Finset.sum_neg_distrib] at hrot
  linarith [hsum e]

private theorem neg_complexCodifferentialOrZero_funSMulₗ_kahlerTwoForm (f : C^∞⟮I, M; ℝ⟯) :
    -complexCodifferentialOrZero o 1
        (mapCoeff Complex.ofRealCLM (funSMulₗ f (J.kahlerTwoForm hJ))) =
      mapCoeff Complex.ofRealCLM (gradInteriorₗ f 1 (J.kahlerTwoForm hJ)) := by
  by_cases h : 1 + 1 ≤ m
  · rw [complexCodifferentialOrZero_eq o (Nat.add_sub_of_le h),
      complexCodifferential_mapCoeff_ofRealCLM, codifferential_funSMulₗ,
      codifferential_kahlerTwoForm_of_isClosed o hJ hc, map_zero, zero_sub,
      map_neg, _root_.neg_neg]
  have hω : J.kahlerTwoForm hJ = 0 := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have hm := (o.fact_finrank_tangentSpace x).out
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact ((J.kahlerTwoForm hJ).val x).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega)
  rw [hω, map_zero, map_zero, map_zero, neg_zero, map_zero, map_zero]

/-- **The Kähler identity on functions.** The term `L d*` vanishes in degree zero.
Closedness of the fundamental form suffices even for an almost complex structure. -/
theorem neg_complexCodifferentialOrZero_lefschetz_zero (φ : SmoothForm I M ℂ 0) :
    -complexCodifferentialOrZero o 1 (complexifyLinearMap (J.lefschetz hJ 0) φ) =
      J.dC φ := by
  refine LinearMap.congr_fun (linearMap_ext_ofRealCLM
    (f := -((complexCodifferentialOrZero o 1).comp (complexifyLinearMap (J.lefschetz hJ 0))))
    (g := J.dC) ?_) φ
  intro a
  let f : C^∞⟮I, M; ℝ⟯ := ⟨_, a.contMDiff_apply_zero⟩
  have hL : J.lefschetz hJ 0 a = funSMulₗ f (J.kahlerTwoForm hJ) := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [lefschetz_apply, coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply_zero_left,
      coe_funSMulₗ, smul_apply]
    simp [ContinuousLinearMap.mul_apply', f]
  rw [LinearMap.neg_apply, LinearMap.comp_apply, complexifyLinearMap_mapCoeff_ofRealCLM, hL,
    neg_complexCodifferentialOrZero_funSMulₗ_kahlerTwoForm o hJ hc]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0] := by
    rw [Matrix.vec_single_eq_const]
    exact funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  rw [hv, dC_apply_apply, ← mextDerivₗ_zero_apply, mextDerivₗ_mapCoeff, coe_mapCoeff,
    RoughForm.mapCoeff_apply, gradInteriorₗ_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    kahlerTwoForm_apply_two, J.inner_apply_left_eq_neg_swap hJ, Manifold.inner_mgradient_right,
    coe_mapCoeff, RoughForm.mapCoeff_apply, mextDerivₗ_zero_apply, map_neg]
  simp [f]

include hN

private theorem parallel_of_closed (x : M) : (lc).hom (lc) J.toEndomorphism x = 0 := by
  have ht : (lc).IsTorsionFree := by
    rw [isTorsionFree_iff, ← torsion_eq_zero_iff]
    exact torsion_leviCivitaConnection_eq_zero I
  exact (J.hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero hJ ht
    (isMetricCompatible_leviCivitaConnection I)).mpr ⟨hc, hN⟩ x

/-- The orthonormal-frame formula for `dᶜ` applied to the complexification of a real form on
a Kähler manifold. The covector factor is dual to `J eᵢ`, while differentiation is along `eᵢ`. -/
theorem dC_mapCoeff_ofRealCLM_apply_eq_sum_wedgeCovector
    (a : SmoothForm I M ℝ k) (x : M)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin (k + 1) → TangentSpace I x) :
    (J.dC (SmoothForm.mapCoeff Complex.ofRealCLM a)).val x v =
      ((∑ i, wedgeCovector (J x (e i)) k
        ((lc).continuousAlternatingMap (Fin k) (trivial ℝ) a.val x (e i))) v : ℂ) := by
  have hp := parallel_of_closed hJ hc hN x
  let c := SmoothForm.mapCoeff Complex.ofRealCLM a
  let b := SmoothForm.mapCoeff Complex.reCLM (J.weilOperator c)
  have hb (y : M) (w : Fin k → TangentSpace I y) :
      b.val y w = a.val y (fun i ↦ J y (w i)) := by
    simp [b, c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hreal : SmoothForm.mapCoeff Complex.ofRealCLM b = J.weilOperator c := by
    apply Subtype.ext
    funext y
    ext w
    rw [J.weilOperator_apply]
    simp [c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hb]
  have hw := SmoothAlmostComplexStructure.mextDerivₗ_weilOperator_of_mextDerivₗ_eq_del_add_delBar
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hN) c
  rw [← hreal, SmoothForm.mextDerivₗ_mapCoeff] at hw
  have he := congrArg (fun z : SmoothForm I M ℂ (k + 1) ↦ z.val x (fun j ↦ -J x (v j))) hw
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    J.weilOperator_apply, apply_neg_apply,
    mextDerivₗ_comp_neg_of_parallel hJ a b hb x hp e v] at he
  exact he.symm

/-- **The smooth Kähler identity** `[L, d*] = dᶜ` on complex-valued forms of positive degree.
Here `L` is the complexification of exterior multiplication by the Kähler form. If the
degree of `L φ` exceeds the dimension, the second term is zero. -/
theorem lefschetz_complexCodifferentialOrZero_sub_complexCodifferentialOrZero_lefschetz
    (φ : SmoothForm I M ℂ (k + 1)) :
    complexifyLinearMap (J.lefschetz hJ k) (complexCodifferentialOrZero o k φ) -
      complexCodifferentialOrZero o (k + 2) (complexifyLinearMap (J.lefschetz hJ (k + 1)) φ) =
        J.dC φ := by
  refine LinearMap.congr_fun (linearMap_ext_ofRealCLM
    (f := (complexifyLinearMap (J.lefschetz hJ k)).comp (complexCodifferentialOrZero o k) -
      (complexCodifferentialOrZero o (k + 2)).comp (complexifyLinearMap (J.lefschetz hJ (k + 1))))
    (g := J.dC) ?_) φ
  intro a
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  obtain ⟨b, hb, hframe⟩ := exists_codifferential_frame o a
  obtain ⟨c, hc', hframe'⟩ := exists_codifferential_frame o (J.lefschetz hJ (k + 1) a)
  rw [hb, complexifyLinearMap_mapCoeff_ofRealCLM, complexifyLinearMap_mapCoeff_ofRealCLM,
    hc', ← map_sub]
  apply Subtype.ext
  funext x
  ext v
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hp := parallel_of_closed hJ hc hN x
  rw [dC_mapCoeff_ofRealCLM_apply_eq_sum_wedgeCovector hJ hc hN a x e v]
  have he : (J.lefschetz hJ k b).val x - c.val x = ∑ i, wedgeCovector (J x (e i)) (k + 1)
      ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x (e i)) := by
    rw [lefschetz_apply_val, hframe x e, hframe' x e, map_neg, map_sum,
      neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [continuousAlternatingMap_lefschetz hJ (isMetricCompatible_leviCivitaConnection I)
      a x (e i) (by rw [hp, zero_apply])]
    have hh := AlmostComplexStructure.formLefschetz_curryLeft_sub_curryLeft_formLefschetz
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) (e i) k
      ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x (e i))
    rw [← neg_sub, hh, _root_.neg_neg, J.almostComplexStructureAt_apply]
  rw [← he]
  simp [RoughForm.mapCoeff_apply]

end SmoothAlmostComplexStructure

end TauCeti
