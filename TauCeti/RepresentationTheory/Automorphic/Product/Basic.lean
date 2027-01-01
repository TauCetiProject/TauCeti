/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Product.Center.Finite
public import TauCeti.Geometry.Lie.Tangent.Prod
public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.Topology.Algebra.Group.ConjAct
import TauCeti.LinearAlgebra.TensorProduct.Pi.Range

/-!
# Smooth functions of finite level on a product of two groups

Let `G × D` and `G' × D'` be two groups, each the product of a real Lie group and a topological
group, such as the groups of adelic points of two algebraic groups. The group of adelic points of
the product of the algebraic groups is `(G × G') × (D × D')`.

The **external product** of `f` on `G × D` and `f'` on `G' × D'` is the function
`((g, g'), (t, t')) ↦ f (g, t) * f' (g', t')`. It extends to an injective homomorphism of algebras
from the algebraic tensor product of the two spaces of smooth functions of finite level
(`externalProduct`, `externalProduct_injective`). It is equivariant for right translation by both
groups, and the complexified Lie algebra of `G × G'` acts on it by the Leibniz rule.

In the other direction, a function `φ` on the product has a **slice** for every point `y` of
`G' × D'`, the function `x ↦ φ (x, y)` on `G × D` (`fstSlice`), and similarly for every point of
`G × D` (`sndSlice`). Taking slices commutes with right translation and with right differentiation
by the remaining factor. If `φ` is finite under the centre of the enveloping algebra of `G × G'`,
then its slices are finite under those of the factors.

By linear algebra a function is a finite sum of external products exactly when its slices along one
factor span a finite-dimensional space (`mem_range_externalProduct_comp_map_iff`). The tensor
product is the algebraic one, without completion.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979), §§1.7, 4.3.
* D. Flath, *Decomposition of representations into tensor products* (1979), Theorems 1–2.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §7.3.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G']
  {D' : Type*} [Group D'] [TopologicalSpace D']

/-- A function on the product group, with the variables of the two factors separated. -/
private def separate : adelicSmoothFunctions (I.prod I') (G × G') (D × D') →ₗ[ℂ]
    G × D → G' × D' → ℂ where
  toFun φ x y := φ.val ((x.1, y.1), (x.2, y.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem separate_injective :
    Function.Injective (separate (I := I) (G := G) (D := D) (I' := I') (G' := G') (D' := D')) :=
  fun _ _ h ↦ Subtype.ext <| funext fun x ↦ congrFun₂ h (x.1.1, x.2.1) (x.1.2, x.2.2)

section Monoid

variable [Monoid G] [Monoid G']

/-! ### The external product -/

variable (I G D I' G' D') in
/-- The **external product** of smooth functions of finite level on `G × D` and on `G' × D'`, as a
homomorphism of algebras from the algebraic tensor product to the functions on the product group:
`f ⊗ f'` goes to `((g, g'), (t, t')) ↦ f (g, t) * f' (g', t')`. -/
def externalProduct : adelicSmoothFunctions I G D ⊗[ℂ] adelicSmoothFunctions I' G' D' →ₐ[ℂ]
    adelicSmoothFunctions (I.prod I') (G × G') (D × D') :=
  Algebra.TensorProduct.productMap
    (comap ContMDiffMonoidMorphism.fst (ContinuousMonoidHom.fst D D'))
    (comap ContMDiffMonoidMorphism.snd (ContinuousMonoidHom.snd D D'))

/-- The external product is the product of the pullbacks along the two projections. -/
theorem externalProduct_tmul (f : adelicSmoothFunctions I G D)
    (f' : adelicSmoothFunctions I' G' D') :
    externalProduct I G D I' G' D' (f ⊗ₜ f') =
      comap ContMDiffMonoidMorphism.fst (ContinuousMonoidHom.fst D D') f *
        comap ContMDiffMonoidMorphism.snd (ContinuousMonoidHom.snd D D') f' :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ f f'

@[simp]
theorem externalProduct_tmul_apply (f : adelicSmoothFunctions I G D)
    (f' : adelicSmoothFunctions I' G' D') (x : (G × G') × D × D') :
    (externalProduct I G D I' G' D' (f ⊗ₜ f')).val x =
      f.val (x.1.1, x.2.1) * f'.val (x.1.2, x.2.2) := by
  simp [externalProduct_tmul]

/-- The external product of functions of levels `J` and `J'` has level `J × J'`. -/
theorem externalProduct_tmul_mem_level {J : Subgroup D} {J' : Subgroup D'}
    {f : adelicSmoothFunctions I G D} {f' : adelicSmoothFunctions I' G' D'}
    (hf : f.val ∈ level I G J) (hf' : f'.val ∈ level I' G' J') :
    (externalProduct I G D I' G' D' (f ⊗ₜ f')).val ∈
      level (I.prod I') (G × G') (J.prod J') := by
  rw [externalProduct_tmul, Subalgebra.coe_mul]
  exact mul_mem
    (level_antitone (fun _ hu ↦ (Subgroup.mem_prod.1 hu).1)
      (comap_mem_level ContMDiffMonoidMorphism.fst (ContinuousMonoidHom.fst D D') hf))
    (level_antitone (fun _ hu ↦ (Subgroup.mem_prod.1 hu).2)
      (comap_mem_level ContMDiffMonoidMorphism.snd (ContinuousMonoidHom.snd D D') hf'))

/-- **The external product is injective** on the algebraic tensor product. -/
theorem externalProduct_injective : Function.Injective (externalProduct I G D I' G' D') := by
  refine Function.Injective.of_comp (f := separate) ?_
  exact injective_of_forall_tmul_apply_eq_mul
    (i := (adelicSmoothFunctions I G D).val.toLinearMap)
    (j := (adelicSmoothFunctions I' G' D').val.toLinearMap)
    (T := separate ∘ₗ (externalProduct I G D I' G' D').toLinearMap)
    Subtype.val_injective Subtype.val_injective fun f f' x y ↦ by simp [separate]

section Translation

variable [ContMDiffMul I ∞ G] [ContMDiffMul I' ∞ G'] [ContinuousConstSMul (ConjAct D) D]
  [ContinuousConstSMul (ConjAct D') D']

/-- The external product intertwines right translation by the two factors with right translation by
the product group. -/
theorem rightTranslate_externalProduct (y : (G × G') × D × D')
    (s : adelicSmoothFunctions I G D ⊗[ℂ] adelicSmoothFunctions I' G' D') :
    rightTranslate (I.prod I') (G × G') (D × D') y (externalProduct I G D I' G' D' s) =
      externalProduct I G D I' G' D'
        (TensorProduct.map (rightTranslate I G D (y.1.1, y.2.1))
          (rightTranslate I' G' D' (y.1.2, y.2.2)) s) := by
  induction s using TensorProduct.inductionOn with
  | tmul f f' => exact Subtype.ext (funext fun x ↦ by simp)
  | add s t hs ht => simp only [map_add, hs, ht]

end Translation

end Monoid

/-! ### Slices -/

section Slice

omit [TopologicalSpace D] [TopologicalSpace D'] in
private theorem comp_fst_mem_level {J : Subgroup (D × D')} {f : (G × G') × D × D' → ℂ}
    (hf : f ∈ level (I.prod I') (G × G') J) (y : G' × D') :
    (fun x : G × D ↦ f ((x.1, y.1), (x.2, y.2))) ∈ level I G (J.comap (MonoidHom.inl D D')) :=
  mem_level_iff.2 ⟨fun t ↦ ((mem_level_iff.1 hf).1 (t, y.2)).comp
      (contMDiff_id.prodMk contMDiff_const),
    fun x u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦ by
      simpa using mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hf).2 (x, y.1) hu) (t, y.2)⟩

omit [TopologicalSpace D] [TopologicalSpace D'] in
private theorem comp_snd_mem_level {J : Subgroup (D × D')} {f : (G × G') × D × D' → ℂ}
    (hf : f ∈ level (I.prod I') (G × G') J) (x : G × D) :
    (fun y : G' × D' ↦ f ((x.1, y.1), (x.2, y.2))) ∈ level I' G' (J.comap (MonoidHom.inr D D')) :=
  mem_level_iff.2 ⟨fun t ↦ ((mem_level_iff.1 hf).1 (x.2, t)).comp
      (contMDiff_const.prodMk contMDiff_id),
    fun y u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦ by
      simpa using mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hf).2 (x.1, y) hu) (x.2, t)⟩

variable (I G D I') in
/-- The **slice** `x ↦ φ (x, y)` along the first factor of a smooth function of finite level on a
product, for a point `y` of the second factor. -/
def fstSlice (y : G' × D') : adelicSmoothFunctions (I.prod I') (G × G') (D × D') →ₗ[ℂ]
    adelicSmoothFunctions I G D where
  toFun φ := ⟨fun x ↦ φ.val ((x.1, y.1), (x.2, y.2)), by
    obtain ⟨J, hJ⟩ := mem_iff.1 φ.property
    exact level_le (J.comap (MonoidHom.inl D D') (Continuous.prodMk_left 1))
      (comp_fst_mem_level hJ y)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I I' G' D') in
/-- The **slice** `y ↦ φ (x, y)` along the second factor of a smooth function of finite level on a
product, for a point `x` of the first factor. -/
def sndSlice (x : G × D) : adelicSmoothFunctions (I.prod I') (G × G') (D × D') →ₗ[ℂ]
    adelicSmoothFunctions I' G' D' where
  toFun φ := ⟨fun y ↦ φ.val ((x.1, y.1), (x.2, y.2)), by
    obtain ⟨J, hJ⟩ := mem_iff.1 φ.property
    exact level_le (J.comap (MonoidHom.inr D D') (Continuous.prodMk_right 1))
      (comp_snd_mem_level hJ x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D'))

@[simp]
theorem fstSlice_apply (y : G' × D') (x : G × D) :
    (fstSlice I G D I' y φ).val x = φ.val ((x.1, y.1), (x.2, y.2)) :=
  (rfl)

@[simp]
theorem sndSlice_apply (x : G × D) (y : G' × D') :
    (sndSlice I I' G' D' x φ).val y = φ.val ((x.1, y.1), (x.2, y.2)) :=
  (rfl)

/-- All slices along the first factor of a function of level `J` have the level `J ∩ D`. -/
theorem fstSlice_mem_level {J : Subgroup (D × D')}
    {φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')}
    (hφ : φ.val ∈ level (I.prod I') (G × G') J) (y : G' × D') :
    (fstSlice I G D I' y φ).val ∈ level I G (J.comap (MonoidHom.inl D D')) :=
  comp_fst_mem_level hφ y

/-- All slices along the second factor of a function of level `J` have the level `J ∩ D'`. -/
theorem sndSlice_mem_level {J : Subgroup (D × D')}
    {φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')}
    (hφ : φ.val ∈ level (I.prod I') (G × G') J) (x : G × D) :
    (sndSlice I I' G' D' x φ).val ∈ level I' G' (J.comap (MonoidHom.inr D D')) :=
  comp_snd_mem_level hφ x

variable [Monoid G] [Monoid G']

/-- The slices of an external product along the first factor are multiples of the first function. -/
@[simp]
theorem fstSlice_externalProduct_tmul (y : G' × D') (f : adelicSmoothFunctions I G D)
    (f' : adelicSmoothFunctions I' G' D') :
    fstSlice I G D I' y (externalProduct I G D I' G' D' (f ⊗ₜ f')) = f'.val y • f :=
  Subtype.ext (funext fun x ↦ by simp [mul_comm])

/-- The slices of an external product along the second factor are multiples of the second
function. -/
@[simp]
theorem sndSlice_externalProduct_tmul (x : G × D) (f : adelicSmoothFunctions I G D)
    (f' : adelicSmoothFunctions I' G' D') :
    sndSlice I I' G' D' x (externalProduct I G D I' G' D' (f ⊗ₜ f')) = f.val x • f' :=
  Subtype.ext (funext fun y ↦ by simp)

/-- **The functions on a product that are finite sums of external products.** Let `V` and `V'` be
spaces of smooth functions of finite level on `G × D` and on `G' × D'`. A function `φ` on the
product group is a finite sum of external products of functions in `V` and in `V'` exactly when its
slices along the first factor lie in `V` and span a finite-dimensional space, and its slices along
the second factor lie in `V'`. -/
theorem mem_range_externalProduct_comp_map_iff {V : Submodule ℂ (adelicSmoothFunctions I G D)}
    {V' : Submodule ℂ (adelicSmoothFunctions I' G' D')} :
    φ ∈ LinearMap.range ((externalProduct I G D I' G' D').toLinearMap ∘ₗ
        TensorProduct.map V.subtype V'.subtype) ↔
      FiniteDimensional ℂ
          (Submodule.span ℂ (Set.range fun y : G' × D' ↦ fstSlice I G D I' y φ)) ∧
        (∀ y : G' × D', fstSlice I G D I' y φ ∈ V) ∧
        ∀ x : G × D, sndSlice I I' G' D' x φ ∈ V' := by
  let i : V →ₗ[ℂ] G × D → ℂ := (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ V.subtype
  let j : V' →ₗ[ℂ] G' × D' → ℂ := (adelicSmoothFunctions I' G' D').val.toLinearMap ∘ₗ V'.subtype
  let T := (externalProduct I G D I' G' D').toLinearMap ∘ₗ TensorProduct.map V.subtype V'.subtype
  have key := mem_range_iff_of_forall_tmul_apply_eq_mul (i := i) (j := j) (T := separate ∘ₗ T)
    (fun f f' x y ↦ by simp [separate, T, i, j]) (F := separate φ)
  have hfst (y : G' × D') : (fun x : G × D ↦ separate φ x y) =
      (adelicSmoothFunctions I G D).val.toLinearMap (fstSlice I G D I' y φ) :=
    funext fun x ↦ (fstSlice_apply φ y x).symm
  have hsnd (x : G × D) : separate φ x =
      (adelicSmoothFunctions I' G' D').val.toLinearMap (sndSlice I I' G' D' x φ) :=
    funext fun y ↦ (sndSlice_apply φ x y).symm
  have hi : Function.Injective (adelicSmoothFunctions I G D).val.toLinearMap :=
    Subtype.val_injective
  have hj : Function.Injective (adelicSmoothFunctions I' G' D').val.toLinearMap :=
    Subtype.val_injective
  have hspan : Submodule.span ℂ (Set.range fun (y : G' × D') (x : G × D) ↦ separate φ x y) =
      (Submodule.span ℂ (Set.range fun y : G' × D' ↦ fstSlice I G D I' y φ)).map
        (adelicSmoothFunctions I G D).val.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun g ↦ Submodule.span ℂ (Set.range g)) (funext hfst)
  refine Iff.trans ?_ (key.trans (and_congr ?_
    (and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun x ↦ ?_))))
  · exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, congrArg separate ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, separate_injective ht⟩⟩
  · rw [hspan]
    exact (Module.Finite.equiv_iff (Submodule.equivMapOfInjective _ hi _)).symm
  · rw [hfst]
    exact ⟨fun ⟨v, hv⟩ ↦ hi hv ▸ v.property, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩
  · rw [hsnd]
    exact ⟨fun ⟨v, hv⟩ ↦ hj hv ▸ v.property, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

section Translation

variable [ContMDiffMul I ∞ G] [ContMDiffMul I' ∞ G'] [ContinuousConstSMul (ConjAct D) D]
  [ContinuousConstSMul (ConjAct D') D']

/-- The slice at `y` along the first factor is the restriction to the first factor of the right
translate by `y`. -/
theorem fstSlice_eq_comap_rightTranslate (y : G' × D') :
    fstSlice I G D I' y φ =
      comap ContMDiffMonoidMorphism.inl (ContinuousMonoidHom.inl D D')
        (rightTranslate (I.prod I') (G × G') (D × D') ((1, y.1), (1, y.2)) φ) :=
  Subtype.ext (funext fun x ↦ by simp)

/-- The slice at `x` along the second factor is the restriction to the second factor of the right
translate by `x`. -/
theorem sndSlice_eq_comap_rightTranslate (x : G × D) :
    sndSlice I I' G' D' x φ =
      comap ContMDiffMonoidMorphism.inr (ContinuousMonoidHom.inr D D')
        (rightTranslate (I.prod I') (G × G') (D × D') ((x.1, 1), (x.2, 1)) φ) :=
  Subtype.ext (funext fun y ↦ by simp)

/-- Taking slices along the first factor commutes with right translation by that factor. -/
theorem rightTranslate_fstSlice (y : G' × D') (x : G × D) :
    rightTranslate I G D x (fstSlice I G D I' y φ) =
      fstSlice I G D I' y
        (rightTranslate (I.prod I') (G × G') (D × D') ((x.1, 1), (x.2, 1)) φ) :=
  Subtype.ext (funext fun z ↦ by simp)

/-- Taking slices along the second factor commutes with right translation by that factor. -/
theorem rightTranslate_sndSlice (x : G × D) (y : G' × D') :
    rightTranslate I' G' D' y (sndSlice I I' G' D' x φ) =
      sndSlice I I' G' D' x
        (rightTranslate (I.prod I') (G × G') (D × D') ((1, y.1), (1, y.2)) φ) :=
  Subtype.ext (funext fun z ↦ by simp)

end Translation

end Slice

section Group

variable [Group G] [LieGroup I ∞ G] [CompleteSpace E] [Group G'] [LieGroup I' ∞ G']
  [CompleteSpace E']

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open TauCeti.UniversalEnvelopingAlgebra

/-! ### The action of the Lie algebra and of the centre -/

/-- **The Leibniz rule for external products**: the complexified Lie algebra of `G × G'` acts on the
external product of `f` and `f'` through its projections to those of `G` and `G'`. -/
theorem lie_externalProduct_tmul (X : ℂ ⊗[ℝ] GroupLieAlgebra (I.prod I') (G × G'))
    (f : adelicSmoothFunctions I G D) (f' : adelicSmoothFunctions I' G' D') :
    ⁅X, externalProduct I G D I' G' D' (f ⊗ₜ f')⁆ =
      externalProduct I G D I' G' D'
          (⁅(Lie.baseChangeGroupLieAlgebraProdEquiv I G I' G' ℂ X).1, f⁆ ⊗ₜ f') +
        externalProduct I G D I' G' D'
          (f ⊗ₜ ⁅(Lie.baseChangeGroupLieAlgebraProdEquiv I G I' G' ℂ X).2, f'⁆) := by
  have h₁ := comap_lie (ContMDiffMonoidMorphism.fst (I := I) (I' := I') (n := ∞) (G := G)
    (G' := G')) (ContinuousMonoidHom.fst D D') X f
  have h₂ := comap_lie (ContMDiffMonoidMorphism.snd (I := I) (I' := I') (n := ∞) (G := G)
    (G' := G')) (ContinuousMonoidHom.snd D D') X f'
  rw [ContMDiffMonoidMorphism.toMonoidHom_fst] at h₁
  rw [ContMDiffMonoidMorphism.toMonoidHom_snd] at h₂
  simp only [externalProduct_tmul, Lie.baseChangeGroupLieAlgebraProdEquiv_apply, h₁, h₂]
  rw [lie_eq_derivedAction, derivedAction_mul, add_comm, mul_comm (comap _ _ f'),
    ← lie_eq_derivedAction, ← lie_eq_derivedAction]

/-- The external product of two functions finite under the centres of the enveloping algebras is
finite under the centre of the enveloping algebra of the product. -/
theorem isCenterFinite_externalProduct_tmul {f : adelicSmoothFunctions I G D}
    {f' : adelicSmoothFunctions I' G' D'}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f)
    (hf' : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' G') f') :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod I') (G × G'))
      (externalProduct I G D I' G' D' (f ⊗ₜ f')) :=
  hf.map₂ hf' (Lie.baseChangeGroupLieAlgebraProdEquiv I G I' G' ℂ)
    (TensorProduct.curry (externalProduct I G D I' G' D').toLinearMap)
    fun X f f' ↦ by
      simpa only [TensorProduct.curry_apply, AlgHom.toLinearMap_apply] using
        lie_externalProduct_tmul X f f'

/-- Taking slices along the first factor commutes with right differentiation by the complexified Lie
algebra of that factor. -/
theorem lie_fstSlice (y : G' × D') (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')) :
    ⁅X, fstSlice I G D I' y φ⁆ =
      fstSlice I G D I' y
        ⁅((MonoidHom.inl G G').groupLieAlgebraMap I (I.prod I')).toLinearMap.baseChange ℂ X,
          φ⁆ := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  have h := lie_apply_of_forall_apply_eq_mul
    (ContMDiffMonoidMorphism.inl (I := I) (I' := I') (n := ∞) (G := G) (G' := G'))
    (f := φ) (F := fstSlice I G D I' y φ) (b := (1, y.1)) (θ := fun t ↦ (t, y.2))
    (fun x t ↦ by simp) X x t
  rw [ContMDiffMonoidMorphism.toMonoidHom_inl] at h
  simpa using h

/-- The slices along the first factor of a function finite under the centre of the enveloping
algebra of a product are finite under that of the first factor. -/
theorem isCenterFinite_fstSlice {φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')}
    (hφ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod I') (G × G')) φ) (y : G' × D') :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (fstSlice I G D I' y φ) :=
  hφ.map_of_lie_symm_inl (Lie.baseChangeGroupLieAlgebraProdEquiv I G I' G' ℂ) _ fun X ψ ↦ by
    rw [Lie.baseChangeGroupLieAlgebraProdEquiv_symm_inl, lie_fstSlice]

/-- Taking slices along the second factor commutes with right differentiation by the complexified
Lie algebra of that factor. -/
theorem lie_sndSlice (x : G × D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I' G')
    (φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')) :
    ⁅X, sndSlice I I' G' D' x φ⁆ =
      sndSlice I I' G' D' x
        ⁅((MonoidHom.inr G G').groupLieAlgebraMap I' (I.prod I')).toLinearMap.baseChange ℂ X,
          φ⁆ := by
  refine Subtype.ext (funext fun ⟨y, t⟩ ↦ ?_)
  have h := lie_apply_of_forall_apply_eq_mul
    (ContMDiffMonoidMorphism.inr (I := I) (I' := I') (n := ∞) (G := G) (G' := G'))
    (f := φ) (F := sndSlice I I' G' D' x φ) (b := (x.1, 1)) (θ := fun t ↦ (x.2, t))
    (fun y t ↦ by simp) X y t
  rw [ContMDiffMonoidMorphism.toMonoidHom_inr] at h
  simpa using h

/-- The slices along the second factor of a function finite under the centre of the enveloping
algebra of a product are finite under that of the second factor. -/
theorem isCenterFinite_sndSlice {φ : adelicSmoothFunctions (I.prod I') (G × G') (D × D')}
    (hφ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (I.prod I') (G × G')) φ) (x : G × D) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' G') (sndSlice I I' G' D' x φ) :=
  hφ.map_of_lie_symm_inr (Lie.baseChangeGroupLieAlgebraProdEquiv I G I' G' ℂ) _ fun X ψ ↦ by
    rw [Lie.baseChangeGroupLieAlgebraProdEquiv_symm_inr, lie_sndSlice]

end Group

end TauCeti.adelicSmoothFunctions
