/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.NumericalClass
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Acyclic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The class of a coherent sheaf twisted by a line bundle

Let `X` be an integral scheme, proper over a field `k` and of dimension at most one, possibly
singular. For a line bundle `L` and a coherent sheaf `M` on `X` the twist `L ⊗ M` has the rank of
`M` and the degree `deg M + rk M · deg L`, so its numerical class is the class of `M` twisted by
the integer `deg L` (`TauCeti.CurveSheafClass.twist`).

The proof is a dévissage. The formula is additive in short exact sequences and holds for torsion
sheaves, whose Euler characteristic does not change under twisting, and for line bundles. Every
nonzero coherent sheaf `Q` receives a nonzero morphism from a line bundle, a negative power of an
ample one, and the image of this morphism is a line bundle or a torsion sheaf. So every nonzero
quotient of `M` has a nonzero subsheaf for which the formula holds, and the formula holds for `M` by
`CategoryTheory.ObjectProperty.prop_of_forall_epi_exists_mono`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerDegree_tensorObj_invertibleSheaf`:
  `deg (L ⊗ M) = deg M + rk M · deg L`.
* `AlgebraicGeometry.Scheme.Modules.curveSheafClass_tensorObj_invertibleSheaf`: the class of `L ⊗ M`
  is the class of `M` twisted by `deg L`.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensorObj_dual`:
  `χ(M ⊗ L^∨) = deg M - rk M · deg L + rk M · χ(𝒪_X)`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.AcyclicallyGenerates.finrank_cohomology_zero`: the
  same formula for `h⁰(M ⊗ L^∨)` when `L` acyclically generates `M`.

## References

* [The Stacks Project, Lemma 0AYV](https://stacks.math.columbia.edu/tag/0AYV).
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A nonzero coherent sheaf on a Noetherian integral scheme with an ample line bundle has a
coherent subsheaf which is a line bundle, or a nonzero coherent subsheaf of rank zero. -/
private theorem exists_mono_invertibleSheaf_or_genericRank_eq_zero {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {B : InvertibleSheaf X} (hB : (LineBundleClass.mk B).IsAmple)
    {Q : FinitelyPresentedSheaf X} (hQ : ¬ IsZero Q) :
    (∃ (K : InvertibleSheaf X) (f : (InvertibleSheaf.toFinitelyPresented X).obj K ⟶ Q), Mono f) ∨
      ∃ (T : FinitelyPresentedSheaf X) (t : T ⟶ Q), Mono t ∧ ¬ IsZero T ∧
        ((toModules X).obj T).genericRank = 0 := by
  -- `Q` is a quotient of a sum of copies of a line bundle `K`, so it receives a nonzero `f : K ⟶ Q`
  obtain ⟨n, m, q, _⟩ := ((toModules X).obj Q).exists_epi_biproduct_tensorPow_dual_of_isAmple B hB
  let K := (TauCeti.tensorPow B n).dual
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι (fun _ : Fin m ↦ K.obj) i ≫ q ≠ 0 := by
    by_contra! h
    exact hQ ((toModules X).isZero_of_isZero_obj (IsZero.of_epi_eq_zero q
      (biproduct.hom_ext' _ _ fun i ↦ (h i).trans comp_zero.symm)))
  let f : (InvertibleSheaf.toFinitelyPresented X).obj K ⟶ Q := (toModules X).preimage
    (X := (InvertibleSheaf.toFinitelyPresented X).obj K) (biproduct.ι (fun _ : Fin m ↦ K.obj) i ≫ q)
  have hf : f ≠ 0 := by
    rwa [Ne, ← (toModules X).map_eq_zero_iff, (toModules X).map_preimage]
  by_cases hm : Mono f
  · exact .inl ⟨K, f, hm⟩
  -- if `f` has a kernel, the kernel has rank one and the image of `f` has rank zero
  refine .inr ⟨image f, image.ι f, inferInstance, fun h ↦ hf ?_, ?_⟩
  · rw [← image.fac f, h.eq_zero_of_src (image.ι f), comp_zero]
  have hr : ((toModules X).obj ((InvertibleSheaf.toFinitelyPresented X).obj K)).genericRank =
      ((toModules X).obj (kernel f)).genericRank + ((toModules X).obj (image f)).genericRank :=
    FinitelyPresentedSheaf.genericRank_eq_add_of_shortExact
      (ShortComplex.exact_kernel f).shortExact_factorThruImage
  have hk : ((toModules X).obj (kernel f)).genericRank ≠ 0 := fun h ↦ hm <|
    Preadditive.mono_of_isZero_kernel f <| isZero_of_mono_of_genericRank_eq_zero
      ((InvertibleSheaf.toFiniteLocallyFree X).obj K) (kernel.ι f) h
  rw [InvertibleSheaf.toModules_obj_toFinitelyPresented_obj, K.genericRank_obj] at hr
  omega

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X)
  {M : X.Modules} [M.IsFinitePresentation]

include hX

/-- Tensoring a torsion sheaf with a line bundle does not change its degree. -/
private theorem eulerDegree_tensorObj_of_genericRank_eq_zero (h : M.genericRank = 0) :
    (L.obj ⊗ M).eulerDegree k = M.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k h,
    eulerDegree_eq_eulerCharBelow_of_genericRank_eq_zero k
      (by rw [genericRank_tensorObj, h, mul_zero])]
  simpa using eulerCharBelow_tensor_of_finite_support k ((InvertibleSheaf.toFixedRankOne X).obj L) M
    (M.finite_setOf_nontrivial_stalk_of_genericRank_eq_zero hX h) 2

/-- The formula for the degree of a twist passes to extensions. -/
private theorem eulerDegree_tensorObj_of_shortExact [IsLocallyNoetherian X]
    {S : ShortComplex (FinitelyPresentedSheaf X)} (hS : S.ShortExact)
    (h₁ : (L.obj ⊗ (toModules X).obj S.X₁).eulerDegree k =
      ((toModules X).obj S.X₁).eulerDegree k +
        ((toModules X).obj S.X₁).genericRank * L.eulerDegree k)
    (h₃ : (L.obj ⊗ (toModules X).obj S.X₃).eulerDegree k =
      ((toModules X).obj S.X₃).eulerDegree k +
        ((toModules X).obj S.X₃).genericRank * L.eulerDegree k) :
    (L.obj ⊗ (toModules X).obj S.X₂).eulerDegree k =
      ((toModules X).obj S.X₂).eulerDegree k +
        ((toModules X).obj S.X₂).genericRank * L.eulerDegree k := by
  have hS' := hS.map_of_exact (toModules X)
  have : (S.map (toModules X)).X₁.IsFinitePresentation := S.X₁.property
  have : (S.map (toModules X)).X₂.IsFinitePresentation := S.X₂.property
  have : ((S.map (toModules X)).map (tensorLeft L.obj)).X₁.IsFinitePresentation :=
    isFinitePresentation_tensorObj X L.obj ((toModules X).obj S.X₁)
  have : ((S.map (toModules X)).map (tensorLeft L.obj)).X₂.IsFinitePresentation :=
    isFinitePresentation_tensorObj X L.obj ((toModules X).obj S.X₂)
  have e₁ := eulerDegree_eq_add_of_shortExact k hX hS'
  have e₂ := eulerDegree_eq_add_of_shortExact k hX (shortExact_map_tensorLeft L.obj hS')
  have e₃ := congrArg (Nat.cast (R := ℤ))
    (FinitelyPresentedSheaf.genericRank_eq_add_of_shortExact hS)
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    curriedTensor_obj_obj] at e₁ e₂
  push_cast at e₃
  linear_combination e₂ - e₁ + h₁ + h₃ - L.eulerDegree k * e₃

/-- **The degree of a twist.** On an integral scheme `X` proper over `k` of dimension at most one,
possibly singular, tensoring a coherent sheaf `M` with a line bundle `L` adds `rk M · deg L` to the
degree. -/
theorem eulerDegree_tensorObj_invertibleSheaf :
    (L.obj ⊗ M).eulerDegree k = M.eulerDegree k + M.genericRank * L.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  have : X.IsProjectiveOver k := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one hX
  obtain ⟨B, hB, -⟩ :=
    Scheme.IsProjectiveOver.exists_isAmple_isGloballyGenerated_subsingleton_cohomology_one k
      (X := X)
  let P : ObjectProperty (FinitelyPresentedSheaf X) := fun F ↦
    (L.obj ⊗ (toModules X).obj F).eulerDegree k =
      ((toModules X).obj F).eulerDegree k + ((toModules X).obj F).genericRank * L.eulerDegree k
  have hP₀ (F : FinitelyPresentedSheaf X) (h : ((toModules X).obj F).genericRank = 0) : P F := by
    simp only [P, h, eulerDegree_tensorObj_of_genericRank_eq_zero k hX L h, Nat.cast_zero,
      zero_mul, add_zero]
  have hP₁ (K : InvertibleSheaf X) : P ((InvertibleSheaf.toFinitelyPresented X).obj K) := by
    simp only [P, InvertibleSheaf.toModules_obj_toFinitelyPresented_obj]
    rw [eulerDegree_congr k (InvertibleSheaf.tensorProductObjIso L K).symm,
      InvertibleSheaf.eulerDegree_obj, InvertibleSheaf.eulerDegree_tensorProduct,
      InvertibleSheaf.eulerDegree_obj, K.genericRank_obj, Nat.cast_one, one_mul, add_comm]
  have : P.ContainsZero := ⟨⟨_, isZero_zero _, hP₀ _ (genericRank_eq_zero_of_isZero
    ((toModules X).map_isZero (isZero_zero _)))⟩⟩
  have : P.IsClosedUnderExtensions := ⟨fun hS ↦ eulerDegree_tensorObj_of_shortExact k hX L hS⟩
  refine P.prop_of_forall_epi_exists_mono ⟨M, ‹_›⟩ fun Q p _ hQ ↦ ?_
  obtain ⟨K, f, hf⟩ | ⟨T, t, ht, hT, h0⟩ :=
    exists_mono_invertibleSheaf_or_genericRank_eq_zero hB hQ
  · refine ⟨_, f, hf, hP₁ K, fun h ↦ one_ne_zero (K.genericRank_obj.symm.trans ?_)⟩
    exact genericRank_eq_zero_of_isZero ((toModules X).map_isZero h)
  · exact ⟨T, t, ht, hP₀ T h0, hT⟩

/-- **The class of a twist.** On an integral scheme `X` proper over `k` of dimension at most one,
possibly singular, the numerical class of `L ⊗ M`, for a line bundle `L` and a coherent sheaf `M`,
is the class of `M` twisted by `deg L`: the rank is unchanged and `rk M · deg L` is added to the
degree. -/
theorem curveSheafClass_tensorObj_invertibleSheaf :
    (L.obj ⊗ M).curveSheafClass k = (M.curveSheafClass k).twist (L.eulerDegree k) :=
  TauCeti.CurveSheafClass.ext (by simp [L.genericRank_obj])
    (by simpa using eulerDegree_tensorObj_invertibleSheaf k hX L)

/-- **Riemann–Roch for a twist by a dual.** On an integral scheme `X` proper over `k` of dimension
at most one, possibly singular, `χ(M ⊗ L^∨) = deg M - rk M · deg L + rk M · χ(𝒪_X)` for a coherent
sheaf `M` and a line bundle `L`. -/
theorem eulerCharBelow_tensorObj_dual :
    eulerCharBelow k X (M ⊗ L.dual.obj) 2 = M.eulerDegree k - M.genericRank * L.eulerDegree k +
      M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  rw [eulerCharBelow_congr k (β_ M L.dual.obj), eulerCharBelow_eq_eulerDegree_add,
    eulerDegree_tensorObj_invertibleSheaf k hX, genericRank_tensorObj, L.dual.genericRank_obj,
    InvertibleSheaf.eulerDegree_dual, one_mul]
  ring

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

/-- If a line bundle `A` acyclically generates a coherent sheaf `M`, on an integral scheme proper
over `k` of dimension at most one, then the dimension of `H⁰(X, M ⊗ A^∨)` only depends on `A` and on
the rank and the degree of `M`. -/
theorem AcyclicallyGenerates.finrank_cohomology_zero (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {A : InvertibleSheaf X} {M : X.Modules}
    [M.IsFinitePresentation] (h : A.AcyclicallyGenerates M) :
    (Module.finrank k (Cohomology (M ⊗ A.dual.obj) 0) : ℤ) =
      M.eulerDegree k - M.genericRank * A.eulerDegree k +
        M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  have := h.subsingleton_cohomology_one
  rw [← eulerCharBelow_tensorObj_dual k hX, eulerCharBelow_two,
    Module.finrank_zero_of_subsingleton (M := Cohomology (M ⊗ A.dual.obj) 1), Nat.cast_zero,
    sub_zero]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
