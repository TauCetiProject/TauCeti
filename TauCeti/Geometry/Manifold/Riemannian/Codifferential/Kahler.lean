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
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Codifferential
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection

/-!
# The Kähler commutator on smooth forms

On a Kähler manifold the commutator of exterior multiplication by the fundamental form
and the codifferential is `[L, d*] = dᶜ`, with `dᶜ = i (∂bar - ∂)`. This is a local identity.
The proof restricts the codifferential trace formula to Hausdorff charts, so the result
requires neither global separation nor compactness. It holds for either orientation.

In an orthonormal basis `eᵢ`, parallelism of `J` gives
`dᶜ α = ∑ᵢ (J eᵢ)♭ ∧ ∇_{eᵢ} α` by conjugating the exterior derivative by the Weil operator.
The trace formula for `d*` gives the same sum for the commutator, since `L` is parallel and
`[L, ιᵥ]` is minus exterior multiplication by `(J v)♭`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.lefschetz_complexCodifferential_zero` treats functions.
* `TauCeti.SmoothAlmostComplexStructure.lefschetz_complexCodifferential_sub` treats every
  positive degree. The codifferential is extended by zero above the real dimension.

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
    cov.exists_tangentField_covariantDerivative_eq_zero x u (v i)
  let T (i : Fin k) (y : M) := J y (S i y)
  have ht (i) : MDiffAt (T% (T i)) x := J.mdifferentiableAt_apply (hs i)
  have htz (i) : cov (T i) x u = 0 := by
    unfold T
    rw [cov.covariantDerivative_clm_apply_of_hom_eq_zero cov
      (J.mdifferentiableAt_toEndomorphism x) (hs i) hp u, hz, map_zero]
  have he : v = fun i ↦ S i x := funext fun i ↦ (hx i).symm
  rw [he, cov.continuousAlternatingMap_apply_of_parallel b x u hs hz]
  simp only [hb]
  exact (cov.continuousAlternatingMap_apply_of_parallel a x u ht htz).symm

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

/-- The complex codifferential, extended by zero on inputs of degree greater than the
dimension. This lets one write commutators with degree-raising operators at the top degree. -/
def complexCodifferentialOrZero (k : ℕ) :
    SmoothForm I M ℂ (k + 1) →ₗ[ℂ] SmoothForm I M ℂ k :=
  if h : k + 1 ≤ m then complexCodifferential o (Nat.add_sub_of_le h) else 0

/-- In the dimension range of the usual codifferential the extension agrees with it. -/
theorem complexCodifferentialOrZero_eq {l : ℕ} (hkl : k + 1 + l = m) :
    complexCodifferentialOrZero o k = complexCodifferential o hkl := by
  have h : k + 1 ≤ m := by omega
  have hl : m - (k + 1) = l := by omega
  subst l
  exact dite_eq_left h

/-- The extended codifferential vanishes above the dimension. -/
theorem complexCodifferentialOrZero_eq_zero (h : m < k + 1) :
    complexCodifferentialOrZero o k = 0 :=
  dite_eq_right (not_le.mpr h)

open scoped TauCeti
open TopologicalSpace

-- Pull back the test fields along an open inclusion. Their covariant derivatives
-- still vanish at the chosen point by naturality of the Levi-Civita connection.
private theorem covariantDerivative_restrict_apply (U : Opens M) (a : SmoothForm I M ℝ k)
    (x : U) (v : TangentSpace I x) (w : Fin k → TangentSpace I x) :
    (leviCivitaConnection I U).continuousAlternatingMap (Fin k) (trivial ℝ)
      (mpullback (Subtype.val : U → M) contMDiff_subtypeVal a).val x v w =
    (lc).continuousAlternatingMap (Fin k) (trivial ℝ) a.val x.val
      (mfderiv I I (Subtype.val : U → M) x v)
      (fun i ↦ mfderiv I I (Subtype.val : U → M) x (w i)) := by
  let f : U → M := Subtype.val
  have hf : IsLocalRiemannianIsometry I I f := IsLocalRiemannianIsometry.subtype_val U
  choose S hs hx hz using fun i ↦ (lc).exists_tangentField_covariantDerivative_eq_zero
    (f x) (mfderiv I I f x v) (mfderiv I I f x (w i))
  let T i := VectorField.mpullback I I f (S i)
  have ht (i) : MDiffAt (T% (T i)) x := hf.mdifferentiableAt_mpullback (hs i)
  have htz (i) : leviCivitaConnection I U (T i) x v = 0 := by
    apply hf.mfderiv_injective x
    rw [map_zero]
    exact (hf.mfderiv_leviCivitaConnection_mpullback (hs i) v).trans (hz i)
  have hw (i) : T i x = w i := (hf.mpullback_apply_eq_iff (S i) _).mpr (hx i)
  have ha := (leviCivitaConnection I U).continuousAlternatingMap_apply_of_parallel
    (mpullback f contMDiff_subtypeVal a) x v ht htz
  have hb := (lc).continuousAlternatingMap_apply_of_parallel a (f x) (mfderiv I I f x v) hs hz
  simp only [hw] at ha
  simp only [mpullback_apply, T, hf.mfderiv_apply_mpullback] at ha
  simp only [hx] at hb
  exact ha.trans ((mvfderiv_comp_apply x (a.mdifferentiableAt_apply_vectorField hs)
    (hf.contMDiff.mdifferentiableAt (by simp)) v).trans hb.symm)

-- The trace formula is local. Apply it on a Hausdorff chart and transport the basis back.
private theorem codifferential_frame_local {l : ℕ} (hkl : k + 1 + l = m)
    (a : SmoothForm I M ℝ (k + 1)) (x : M) {ι : Type} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (codifferential o hkl a).val x = -∑ i, ((lc).continuousAlternatingMap (Fin (k + 1))
      (trivial ℝ) a.val x (e i)).curryLeft (e i) := by
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨U, hx, hU⟩ := ChartedSpace.exists_opens_mem_t2Space H x
  let y : U := ⟨x, hx⟩
  let f : U → M := Subtype.val
  have hf : IsLocalRiemannianIsometry I I f := IsLocalRiemannianIsometry.subtype_val U
  obtain ⟨A, hA⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv y
  have he (v : TangentSpace I x) : mfderiv I I f y (A.symm v) = v :=
    (hA _).symm.trans (A.apply_symm_apply _)
  ext w
  have h := codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection (o.restrict U)
    hkl (mpullback f contMDiff_subtypeVal a) y (e.map A.symm)
  have hv := DFunLike.congr_fun h (fun i ↦ A.symm (w i))
  rw [codifferential_mpullback_subtypeVal, mpullback_apply] at hv
  dsimp only [f] at hv he
  have hw (z : TangentSpace I x) :
      (fun j ↦ mfderiv I I (Subtype.val : U → M) y
        (Matrix.vecCons (A.symm z) (fun i ↦ A.symm (w i)) j)) = Matrix.vecCons z w := by
    funext j
    cases j using Fin.cases with
    | zero => exact he z
    | succ i => exact he (w i)
  simp only [he, hw, neg_apply, sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    OrthonormalBasis.map_apply, covariantDerivative_restrict_apply] at hv
  simpa only [neg_apply, sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply] using hv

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
      codifferential_frame_local o _ a x e⟩
  refine ⟨0, by rw [complexCodifferentialOrZero_eq_zero o (by omega), LinearMap.zero_apply,
    map_zero], ?_⟩
  intro x ι _ e
  have hm := (o.fact_finrank_tangentSpace x).out
  rw [Finset.sum_eq_zero, neg_zero]
  · rfl
  · intro i _
    have hz := ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x
      (e i)).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega)
    rw [hz]
    ext
    rfl

end SmoothForm
end Real

namespace SmoothAlmostComplexStructure

open SmoothForm
open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {m k : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
  (hJ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
    ⟪ofComplexManifold E M x u, ofComplexManifold E M x v⟫ = ⟪u, v⟫)
  (hc : ((ofComplexManifold E M).kahlerTwoForm hJ).IsClosed)

local notation "J" => ofComplexManifold E M
local notation "Ir" => 𝓘(ℝ, E)
local notation "lc" => leviCivitaConnection Ir M

include hc

private theorem parallel_of_closed (x : M) : (lc).hom (lc) (J).toEndomorphism x = 0 := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have ht : (lc).IsTorsionFree := by
    rw [isTorsionFree_iff, ← torsion_eq_zero_iff]
    exact torsion_leviCivitaConnection_eq_zero Ir
  exact ((J).hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero hJ ht
    (isMetricCompatible_leviCivitaConnection Ir)).mpr ⟨hc, nijenhuis_ofComplexManifold⟩ x

/-- The orthonormal-frame formula for `dᶜ` applied to the complexification of a real form on
a Kähler manifold. The covector factor is dual to `J eᵢ`, while differentiation is along `eᵢ`. -/
theorem dC_mapCoeff_ofRealCLM_apply_eq_sum_wedgeCovector
    (a : SmoothForm Ir M ℝ k) (x : M)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace Ir x))
    (v : Fin (k + 1) → TangentSpace Ir x) :
    ((J).dC (SmoothForm.mapCoeff Complex.ofRealCLM a)).val x v =
      ((∑ i, wedgeCovector (J x (e i)) k
        ((lc).continuousAlternatingMap (Fin k) (trivial ℝ) a.val x (e i))) v : ℂ) := by
  have hp := parallel_of_closed hJ hc x
  let c := SmoothForm.mapCoeff Complex.ofRealCLM a
  let b := SmoothForm.mapCoeff Complex.reCLM ((J).weilOperator c)
  have hb (y : M) (w : Fin k → TangentSpace Ir y) :
      b.val y w = a.val y (fun i ↦ J y (w i)) := by
    simp [b, c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, (J).weilOperator_apply]
  have hreal : SmoothForm.mapCoeff Complex.ofRealCLM b = (J).weilOperator c := by
    apply Subtype.ext
    funext y
    ext w
    rw [(J).weilOperator_apply]
    simp [c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hb]
  have hw := SmoothAlmostComplexStructure.mextDerivₗ_weilOperator_of_mextDerivₗ_eq_del_add_delBar
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold c
  rw [← hreal, SmoothForm.mextDerivₗ_mapCoeff] at hw
  have he := congrArg (fun z : SmoothForm Ir M ℂ (k + 1) ↦ z.val x (fun j ↦ -J x (v j))) hw
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    (J).weilOperator_apply, apply_neg_apply,
    mextDerivₗ_comp_neg_of_parallel hJ a b hb x hp e v] at he
  exact he.symm

/-- **The Kähler identity on functions.** The term `L d*` vanishes in degree zero. -/
theorem lefschetz_complexCodifferential_zero (φ : SmoothForm Ir M ℂ 0) :
    -complexCodifferentialOrZero o 1 (complexifyLinearMap ((J).lefschetz hJ 0) φ) =
      (J).dC φ := by
  suffices h : ∀ a : SmoothForm Ir M ℝ 0,
      -complexCodifferentialOrZero o 1 (complexifyLinearMap ((J).lefschetz hJ 0)
        (mapCoeff Complex.ofRealCLM a)) = (J).dC (mapCoeff Complex.ofRealCLM a) by
    rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart φ]
    simp only [map_add, map_smul, ← h, smul_neg, neg_add]
  intro a
  rw [complexifyLinearMap_mapCoeff_ofRealCLM]
  obtain ⟨b, hb, hframe⟩ := exists_codifferential_frame o ((J).lefschetz hJ 0 a)
  rw [hb, ← map_neg]
  apply Subtype.ext
  funext x
  ext v
  let e := stdOrthonormalBasis ℝ (TangentSpace Ir x)
  have hp := parallel_of_closed hJ hc x
  rw [dC_mapCoeff_ofRealCLM_apply_eq_sum_wedgeCovector hJ hc a x e v]
  have he : -b.val x = ∑ i, wedgeCovector ((J) x (e i)) 0
      ((lc).continuousAlternatingMap (Fin 0) (trivial ℝ) a.val x (e i)) := by
    rw [hframe x e, _root_.neg_neg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [continuousAlternatingMap_lefschetz hJ (isMetricCompatible_leviCivitaConnection Ir)
      a x (e i) (by rw [hp]; rfl)]
    rw [← (J).almostComplexStructureAt_apply x (e i)]
    exact AlmostComplexStructure.curryLeft_formLefschetz_zero
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) (e i) _
  rw [← he]
  simp [RoughForm.mapCoeff_apply]

/-- **The smooth Kähler identity** `[L, d*] = dᶜ` on complex-valued forms of positive degree.
Here `L` is the complexification of exterior multiplication by the Kähler form. If the
degree of `L φ` exceeds the dimension, the second term is zero. -/
theorem lefschetz_complexCodifferential_sub (φ : SmoothForm Ir M ℂ (k + 1)) :
    complexifyLinearMap ((J).lefschetz hJ k) (complexCodifferentialOrZero o k φ) -
      complexCodifferentialOrZero o (k + 2) (complexifyLinearMap ((J).lefschetz hJ (k + 1)) φ) =
        (J).dC φ := by
  suffices h : ∀ a : SmoothForm Ir M ℝ (k + 1),
      complexifyLinearMap ((J).lefschetz hJ k)
        (complexCodifferentialOrZero o k (mapCoeff Complex.ofRealCLM a)) -
      complexCodifferentialOrZero o (k + 2) (complexifyLinearMap ((J).lefschetz hJ (k + 1))
        (mapCoeff Complex.ofRealCLM a)) = (J).dC (mapCoeff Complex.ofRealCLM a) by
    rw [← ofReal_realPart_add_I_smul_ofReal_imaginaryPart φ]
    simp only [map_add, map_smul, ← h, smul_sub]
    abel
  intro a
  obtain ⟨b, hb, hframe⟩ := exists_codifferential_frame o a
  obtain ⟨c, hc', hframe'⟩ := exists_codifferential_frame o ((J).lefschetz hJ (k + 1) a)
  rw [hb, complexifyLinearMap_mapCoeff_ofRealCLM, complexifyLinearMap_mapCoeff_ofRealCLM,
    hc', ← map_sub]
  apply Subtype.ext
  funext x
  ext v
  let e := stdOrthonormalBasis ℝ (TangentSpace Ir x)
  have hp := parallel_of_closed hJ hc x
  rw [dC_mapCoeff_ofRealCLM_apply_eq_sum_wedgeCovector hJ hc a x e v]
  have he : ((J).lefschetz hJ k b).val x - c.val x = ∑ i, wedgeCovector ((J) x (e i)) (k + 1)
      ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x (e i)) := by
    rw [lefschetz_apply_val, hframe x e, hframe' x e, map_neg, map_sum,
      neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [continuousAlternatingMap_lefschetz hJ (isMetricCompatible_leviCivitaConnection Ir)
      a x (e i) (by rw [hp]; rfl)]
    have hh := AlmostComplexStructure.formLefschetz_curryLeft_sub_curryLeft_formLefschetz
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) (e i) k
      ((lc).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) a.val x (e i))
    rw [← neg_sub, hh, _root_.neg_neg, (J).almostComplexStructureAt_apply]
  rw [← he]
  simp [RoughForm.mapCoeff_apply]

end SmoothAlmostComplexStructure

end TauCeti
