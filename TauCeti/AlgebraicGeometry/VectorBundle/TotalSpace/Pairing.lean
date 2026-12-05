/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-!
# The evaluation pairing between a vector bundle and its dual

For a finite locally free sheaf `E` on a scheme `X`, let `𝕍(E) = Spec_X (Sym E^∨)` be its
geometric total space and `𝕍(E^∨)` that of its dual. This file constructs the evaluation pairing
`⟨ , ⟩ : 𝕍(E) ×_X 𝕍(E^∨) ⟶ 𝕍(𝒪_X)` over `X` (`totalSpacePairing`), with values in the total space
of the trivial line bundle, the additive group scheme `𝔾_{a,X}`. On points it is evaluation: for a
scheme `q : T ⟶ X` over `X`, a point `e` of `𝕍(E)` is a section `s : 𝒪_T ⟶ q^* E` and a point `e'`
of `𝕍(E^∨)` is a linear functional `φ : q^* E ⟶ 𝒪_T` (`totalSpaceHomEquiv`,
`totalSpaceDualHomEquiv`), and `⟨e, e'⟩` is the point of `𝕍(𝒪_X)` given by the function
`φ ∘ s = e'(e)` (`totalSpaceHomEquiv_lift_comp_totalSpacePairing`).

The pairing is bilinear for the group and module structures of the total spaces over the affine
line: it is additive in each variable (`lift_add_left_comp_totalSpacePairing`,
`lift_add_right_comp_totalSpacePairing`), vanishes when either argument lies on the zero section
(`lift_zero_left_comp_totalSpacePairing`, `lift_zero_right_comp_totalSpacePairing`) and commutes
with multiplication by functions in each variable (`lift_smul_left_comp_totalSpacePairing`,
`lift_smul_right_comp_totalSpacePairing`). It satisfies the transpose law
`⟨f e₁, e₂'⟩ = ⟨e₁, f^∨ e₂'⟩` for a morphism `f : E₁ ⟶ E₂`, on points
(`lift_comp_map_comp_totalSpacePairing`) and as an identity of morphisms
`𝕍(E₁) ×_X 𝕍(E₂^∨) ⟶ 𝕍(𝒪_X)` (`map_whiskerRight_comp_totalSpacePairing`).

The pairing is symmetric under biduality: identifying `E` with its double dual `E^∨∨` by
`FiniteLocallyFreeSheaf.evalIso`, the pairing `𝕍(E^∨) ×_X 𝕍(E^∨∨) ⟶ 𝕍(𝒪_X)` of `E^∨` is the
pairing of `E` with its factors exchanged, `⟨e', e⟩ = ⟨e, e'⟩`, on points
(`lift_comp_map_evalIso_hom_comp_totalSpacePairing`) and as an identity of morphisms
(`braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing`).

The pairing commutes with base change along `f : Y ⟶ X`: the pairing of the pulled-back bundle
`f^* E`, followed by the projection `𝕍(𝒪_Y) ≅ 𝕍(f^* 𝒪_X) ⟶ 𝕍(𝒪_X)`, is the pairing of `E` at the
projections `𝕍(f^* E) ⟶ 𝕍(E)` and `𝕍((f^* E)^∨) ≅ 𝕍(f^* E^∨) ⟶ 𝕍(E^∨)`, on points
(`lift_totalSpacePullbackFst_comp_totalSpacePairing`) and as an identity of morphisms
(`map_totalSpacePairing_comp_totalSpacePullbackFst`).

The pairing is nondegenerate on fibres. Over the spectrum of a local ring `R`, through any
`q : Spec R ⟶ X`, a point of `𝕍(E)` that pairs to zero with every point of `𝕍(E^∨)` is zero, and
symmetrically (`forall_lift_comp_totalSpacePairing_eq_zero_iff_left`,
`forall_lift_comp_totalSpacePairing_eq_zero_iff_right`): the pullback `q^* E` is free, and a
nonzero section of a free sheaf has a nonzero coordinate. Over the spectrum of a field `K`, the
pairing with a nonzero point is moreover surjective onto the `K`-points of `𝕍(𝒪_X)`
(`surjective_lift_comp_totalSpacePairing_left`, `surjective_lift_comp_totalSpacePairing_right`),
since a nonzero coordinate of a section is then invertible. This applies on the fibre of `𝕍(E)`
over each point of `X` and on its geometric points: there `⟨e, -⟩` is a nonzero linear form for
every nonzero `e`.

The pairing defines the kernel `⟨ , ⟩^*ℒ_ψ` of the Fourier–Deligne transform on the vector
bundle `𝕍(E)`: the transform pulls a complex back along the projections of `𝕍(E) ×_X 𝕍(E^∨)`
and twists it by the pullback `⟨ , ⟩^*ℒ_ψ` along the pairing of an Artin–Schreier sheaf `ℒ_ψ`
on `𝔾_a`. The bilinearity and transpose laws are what make that kernel multiplicative and
compatible with linear maps, the symmetry under biduality makes the kernel of the dual
bundle `𝕍(E^∨)` the transpose of the kernel of `𝕍(E)`, the base change of the pairing makes
the kernel compatible with base change of the bundle, and nondegeneracy on fibres makes the
restriction of the kernel to the fibre over a nonzero point the pullback of `ℒ_ψ` along a
nonzero linear form.

## Main declarations

* `TauCeti.AlgebraicGeometry.totalSpacePairing`: the pairing `𝕍(E) ×_X 𝕍(E^∨) ⟶ 𝕍(𝒪_X)`;
* `TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_totalSpacePairing`: on points it is
  evaluation of a linear functional at a section;
* `TauCeti.AlgebraicGeometry.lift_add_left_comp_totalSpacePairing`,
  `TauCeti.AlgebraicGeometry.lift_add_right_comp_totalSpacePairing`,
  `TauCeti.AlgebraicGeometry.lift_smul_left_comp_totalSpacePairing` and
  `TauCeti.AlgebraicGeometry.lift_smul_right_comp_totalSpacePairing`: bilinearity;
* `TauCeti.AlgebraicGeometry.map_whiskerRight_comp_totalSpacePairing`: the transpose law;
* `TauCeti.AlgebraicGeometry.braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing`:
  symmetry under biduality;
* `TauCeti.AlgebraicGeometry.lift_totalSpacePullbackFst_comp_totalSpacePairing` and
  `TauCeti.AlgebraicGeometry.map_totalSpacePairing_comp_totalSpacePullbackFst`: base change.
* `TauCeti.AlgebraicGeometry.forall_lift_comp_totalSpacePairing_eq_zero_iff_left` and
  `TauCeti.AlgebraicGeometry.forall_lift_comp_totalSpacePairing_eq_zero_iff_right`:
  nondegeneracy over a local ring;
* `TauCeti.AlgebraicGeometry.surjective_lift_comp_totalSpacePairing_left` and
  `TauCeti.AlgebraicGeometry.surjective_lift_comp_totalSpacePairing_right`: over a field, pairing
  with a nonzero point is surjective.

## References

* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (1.2.1): the pairing and the Fourier kernel.
* N. Katz, G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*,
  Publ. Math. IHÉS 62 (1985), (2.1.1): the pairing, written `Σᵢ xᵢ x'ᵢ` in coordinates.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

/-- **The evaluation pairing of a vector bundle with its dual.** The morphism
`⟨ , ⟩ : 𝕍(E) ×_X 𝕍(E^∨) ⟶ 𝕍(𝒪_X)` over `X` sending a pair of points, a section `s` of `q^* E` and
a linear functional `φ` on `q^* E`, to the function `φ ∘ s`
(`totalSpaceHomEquiv_lift_comp_totalSpacePairing`). It is the point of `𝕍(𝒪_X)` over the product
given by the universal pair of points, the two projections. -/
def totalSpacePairing :
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) ⊗
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((totalSpaceScheme X).obj (𝟙_ (FiniteLocallyFreeSheaf X))) :=
  (totalSpaceHomEquiv (𝟙_ _) _).symm
    (totalSpaceHomEquiv E _ (fst _ _) ≫ totalSpaceDualHomEquiv E _ (snd _ _) ≫
      (Scheme.Modules.pullbackObjUnitIso _).inv)

/-- **The pairing on points is evaluation.** For a scheme `q : T ⟶ X` over `X`, a point `e` of
`𝕍(E)` and a point `e'` of `𝕍(E^∨)`, the point `⟨e, e'⟩` of `𝕍(𝒪_X)` has section
`φ ∘ s : 𝒪_T ⟶ 𝒪_T ≅ q^* 𝒪_X`, where `s` is the section of `q^* E` of `e` and `φ` the linear
functional on `q^* E` of `e'`. Not a `simp` lemma: `simp` rewrites the unit object of finite
locally free sheaves in the type of the section, so the left-hand side is not in normal form. -/
theorem totalSpaceHomEquiv_lift_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceHomEquiv (𝟙_ _) T (lift e e' ≫ totalSpacePairing E) =
      totalSpaceHomEquiv E T e ≫ totalSpaceDualHomEquiv E T e' ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  -- Both sides are natural in the test scheme: write `e` and `e'` as the projections precomposed
  -- with `lift e e'` and pull back the section of the pairing at the universal point.
  have h₁ := (congrArg (totalSpaceHomEquiv (dual E) T) (lift_snd e e').symm).trans
    (totalSpaceHomEquiv_comp (dual E) (lift e e') (snd _ _))
  have h₂ := (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((toQuasicoherent X).obj (dual E)) T) (lift_fst e e').symm).trans
    (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp _ (lift e e') (fst _ _))
  have hP : totalSpaceHomEquiv (𝟙_ _) _ (totalSpacePairing E) =
      totalSpaceHomEquiv (dual E) _ (snd _ _) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) _
          (fst _ _) ≫ (Scheme.Modules.pullbackObjUnitIso _).inv := by
    rw [totalSpacePairing, Equiv.apply_symm_apply]
    exact (totalSpaceHomEquiv_dual_comp_functional_assoc E _ _ _).symm
  rw [totalSpaceHomEquiv_comp (𝟙_ _) (lift e e') (totalSpacePairing E), hP,
    ← totalSpaceHomEquiv_dual_comp_functional_assoc, h₁, h₂]
  exact Scheme.Modules.pullbackObjUnitIso_inv_conj_comp _ _ _ _ _ _

/-- The pairing on points, through the section of `e'` and the linear functional of `e` on
`q^* E^∨`; this is the form used for the second variable. -/
private theorem totalSpaceHomEquiv_lift_comp_totalSpacePairing' {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceHomEquiv (𝟙_ _) T (lift e e' ≫ totalSpacePairing E) =
      totalSpaceHomEquiv (dual E) T e' ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T e ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing, totalSpaceHomEquiv_dual_comp_functional_assoc]

/-- **The pairing is additive in the first variable**: `⟨e₁ + e₂, e'⟩ = ⟨e₁, e'⟩ + ⟨e₂, e'⟩` for
the fibrewise additions of `𝕍(E)` and of `𝕍(𝒪_X)`. -/
theorem lift_add_left_comp_totalSpacePairing {T : Over X}
    (e₁ e₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift (e₁ + e₂) e' ≫ totalSpacePairing E =
      lift e₁ e' ≫ totalSpacePairing E + lift e₂ e' ≫ totalSpacePairing E := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_add]
  simp only [totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing]
  rw [← totalSpaceHomAddEquiv_apply E, map_add, Preadditive.add_comp, totalSpaceHomAddEquiv_apply,
    totalSpaceHomAddEquiv_apply]

/-- **The pairing is additive in the second variable**: `⟨e, e'₁ + e'₂⟩ = ⟨e, e'₁⟩ + ⟨e, e'₂⟩`
for the fibrewise additions of `𝕍(E^∨)` and of `𝕍(𝒪_X)`. -/
theorem lift_add_right_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e'₁ e'₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e (e'₁ + e'₂) ≫ totalSpacePairing E =
      lift e e'₁ ≫ totalSpacePairing E + lift e e'₂ ≫ totalSpacePairing E := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_add]
  simp only [totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  rw [← totalSpaceHomAddEquiv_apply (dual E), map_add, Preadditive.add_comp,
    totalSpaceHomAddEquiv_apply, totalSpaceHomAddEquiv_apply]

/-- **The pairing is linear in the first variable**: `⟨a • e, e'⟩ = a • ⟨e, e'⟩` for a function
`a : T ⟶ 𝔸¹_X`, with the scalar actions of the affine line on `𝕍(E)` and on `𝕍(𝒪_X)`. -/
theorem lift_smul_left_comp_totalSpacePairing {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift (lift a e ≫ relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual E))) e' ≫
        totalSpacePairing E =
      lift a (lift e e' ≫ totalSpacePairing E) ≫
        relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (𝟙_ _))) := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine Eq.trans ?_
    (totalSpaceHomEquiv_lift_comp_smul (𝟙_ _) a (lift e e' ≫ totalSpacePairing E)).symm
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing E _ e').trans ?_
  refine (congrArg (· ≫ _) (totalSpaceHomEquiv_lift_comp_smul E a e)).trans ?_
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing]
  simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  -- the two sides differ only in writing `𝒪_X` as the unit of finite locally free sheaves
  rfl

/-- **The pairing is linear in the second variable**: `⟨e, a • e'⟩ = a • ⟨e, e'⟩` for a function
`a : T ⟶ 𝔸¹_X`, with the scalar actions of the affine line on `𝕍(E^∨)` and on `𝕍(𝒪_X)`. -/
theorem lift_smul_right_comp_totalSpacePairing {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e (lift a e' ≫
          relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (dual E)))) ≫
        totalSpacePairing E =
      lift a (lift e e' ≫ totalSpacePairing E) ≫
        relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (𝟙_ _))) := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine Eq.trans ?_
    (totalSpaceHomEquiv_lift_comp_smul (𝟙_ _) a (lift e e' ≫ totalSpacePairing E)).symm
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing' E e _).trans ?_
  refine (congrArg (· ≫ _) (totalSpaceHomEquiv_lift_comp_smul (dual E) a e')).trans ?_
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  -- the two sides differ only in writing `𝒪_X` as the unit of finite locally free sheaves
  rfl

/-- **The transpose law on points.** For a morphism `f : E₁ ⟶ E₂`, a point `e` of `𝕍(E₁)` and a
point `e'` of `𝕍(E₂^∨)`, `⟨f e, e'⟩ = ⟨e, f^∨ e'⟩`, where `f` and its dual `f^∨ : E₂^∨ ⟶ E₁^∨` act
on points through the induced maps of total spaces. -/
theorem lift_comp_map_comp_totalSpacePairing {E₁ E₂ : FiniteLocallyFreeSheaf X} (f : E₁ ⟶ E₂)
    {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E₁))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E₂))) :
    lift (e ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map f)) e' ≫
        totalSpacePairing E₂ =
      lift e (e' ≫ (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (dualFunctor.map f.op))) ≫ totalSpacePairing E₁ := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing E₂ _ e').trans
    (Eq.trans ?_ (totalSpaceHomEquiv_lift_comp_totalSpacePairing E₁ e _).symm)
  rw [totalSpaceHomEquiv_comp_map]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (totalSpaceDualHomEquiv_comp_map f T e').symm)))

/-- **The transpose law.** For a morphism `f : E₁ ⟶ E₂`, the two morphisms
`𝕍(E₁) ×_X 𝕍(E₂^∨) ⟶ 𝕍(𝒪_X)` obtained by applying `f` to the first factor and pairing on `E₂`,
or applying the dual `f^∨ : E₂^∨ ⟶ E₁^∨` to the second factor and pairing on `E₁`, agree. -/
theorem map_whiskerRight_comp_totalSpacePairing {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (f : E₁ ⟶ E₂) :
    (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map f) ▷
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E₂)) ≫
        totalSpacePairing E₂ =
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E₁) ◁
        (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (dualFunctor.map f.op)) ≫ totalSpacePairing E₁ := by
  have h := lift_comp_map_comp_totalSpacePairing f (fst _ _) (snd _ _)
  rwa [← lift_whiskerRight, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp,
    Category.id_comp] at h

/-- The pairing vanishes on the zero section of `𝕍(E)`: `⟨0, e'⟩ = 0`. -/
@[simp]
theorem lift_zero_left_comp_totalSpacePairing {T : Over X}
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift 0 e' ≫ totalSpacePairing E = 0 := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_zero, totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing,
    ← totalSpaceHomAddEquiv_apply E, map_zero, Limits.zero_comp]

/-- The pairing vanishes on the zero section of `𝕍(E^∨)`: `⟨e, 0⟩ = 0`. -/
@[simp]
theorem lift_zero_right_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    lift e 0 ≫ totalSpacePairing E = 0 := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_zero, totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing',
    ← totalSpaceHomAddEquiv_apply (dual E), map_zero, Limits.zero_comp]

/-- **Symmetry of the pairing under biduality, on points.** For a point `e` of `𝕍(E)` and a point
`e'` of `𝕍(E^∨)`, pairing `e'` with the image of `e` in `𝕍(E^∨∨)` under the biduality
`E ≅ E^∨∨` is pairing `e` with `e'`: `⟨e', e⟩ = ⟨e, e'⟩`. -/
theorem lift_comp_map_evalIso_hom_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e' (e ≫ (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (evalIso E).hom)) ≫ totalSpacePairing (dual E) =
      lift e e' ≫ totalSpacePairing E := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  -- both sides are the linear functional of `e` evaluated at the section of `e'`
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing (dual E) e' _).trans ?_
  refine Eq.trans ?_ (totalSpaceHomEquiv_lift_comp_totalSpacePairing E e e').symm
  refine Eq.trans ?_ (totalSpaceHomEquiv_dual_comp_functional_assoc E e e' _)
  exact congrArg (_ ≫ · ≫ _) (totalSpaceDualHomEquiv_comp_map_evalIso_hom E e)

/-- **Symmetry of the pairing under biduality.** Exchanging the factors of `𝕍(E) ×_X 𝕍(E^∨)`,
identifying `𝕍(E)` with `𝕍(E^∨∨)` by the biduality `E ≅ E^∨∨` and pairing on `E^∨` is the pairing
on `E`. -/
theorem braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing :
    (β_ ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
          ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)))).hom ≫
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)) ◁
          (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (evalIso E).hom) ≫
        totalSpacePairing (dual E) =
      totalSpacePairing E := by
  have h := lift_comp_map_evalIso_hom_comp_totalSpacePairing E (fst _ _) (snd _ _)
  rwa [← lift_whiskerLeft, lift_snd_fst, lift_fst_snd, Category.id_comp, Category.assoc] at h

/-- For `q : T ⟶ Y`, the section of `(q ≫ f)^* 𝒪_X` of the pairing of `E` at the projections to
`𝕍(E)` and `𝕍(E^∨)` of a point `e` of `𝕍(f^* E)` and a point `e'` of `𝕍((f^* E)^∨)` is the linear
functional of `e'` applied to the section of `e`, read through `𝒪_T ≅ (q ≫ f)^* 𝒪_X`. -/
private theorem totalSpaceHomEquiv_lift_totalSpacePullbackFst_comp_totalSpacePairing
    {Y : Scheme.{u}} (f : Y ⟶ X) {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)
        (lift ((Over.map f).map e ≫ totalSpacePullbackFst f E)
          ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
            ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
            totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E) =
      totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e ≫
        totalSpaceDualHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e' ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map f).obj T).hom).inv := by
  -- the section of the projection of `e'` is the section of `e'`, through `(f^* E)^∨ ≅ f^* E^∨`
  have hsec : totalSpaceHomEquiv (dual E) ((Over.map f).obj T)
      ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
        ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
        totalSpacePullbackFst f (dual E)) =
      totalSpaceHomEquiv (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)) T e' ≫
        (Scheme.Modules.pullback T.hom).map ((pullbackDualIso f E).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E))) ≫
        (Scheme.Modules.pullbackComp T.hom f).hom.app (dual E).obj := by
    rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst, totalSpaceHomEquiv_comp_map,
      Functor.map_comp, eqToHom_map]
    simp only [Category.assoc]
  have hA : totalSpaceHomEquiv (dual E) ((Over.map f).obj T)
        ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E))
          ((Over.map f).obj T) ((Over.map f).map e ≫ totalSpacePullbackFst f E) =
      totalSpaceHomEquiv (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)) T e' ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv
          ((toQuasicoherent Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E))) T e := by
    rw [hsec, relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_totalSpacePullbackFst]
    -- the composition comparisons cancel, and so do the two identifications of `(f^* E)^∨`
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      ← pullbackDualIso_hom_hom, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  -- the pairing at the projected points, through the linear functional of the projection of `e`
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  exact ((reassoc_of% hA) _).trans (totalSpaceHomEquiv_dual_comp_functional_assoc _ e e' _)

/-- For `q : T ⟶ Y`, the section of `(q ≫ f)^* 𝒪_X` of the projection to `𝕍(𝒪_X)` of the pairing
of `f^* E` at `(e, e')` is the linear functional of `e'` applied to the section of `e`, read through
`𝒪_T ≅ (q ≫ f)^* 𝒪_X`. -/
private theorem totalSpaceHomEquiv_map_totalSpacePairing_comp_totalSpacePullbackFst
    {Y : Scheme.{u}} (f : Y ⟶ X) {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)
        ((Over.map f).map (lift e e' ≫
          totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
          (MorphismProperty.Over.forget _ _ Y).map
            ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _)) =
      totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e ≫
        totalSpaceDualHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e' ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map f).obj T).hom).inv := by
  rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst, ← Category.assoc (lift e e'),
    totalSpaceHomEquiv_comp_map, totalSpaceHomEquiv_lift_comp_totalSpacePairing,
    pullbackUnitIso_inv_hom]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact congrArg (_ ≫ _ ≫ ·) (Scheme.Modules.pullbackObjUnitIso_inv_comp T.hom f)

section BaseChange

variable {Y : Scheme.{u}} (f : Y ⟶ X)

/-- **Base change of the pairing, on points.** For `f : Y ⟶ X`, a scheme `q : T ⟶ Y` over `Y`, a
point `e` of `𝕍(f^* E)` and a point `e'` of `𝕍((f^* E)^∨)`, project `e` to `𝕍(E)` and `e'`, through
`(f^* E)^∨ ≅ f^* E^∨`, to `𝕍(E^∨)`. The pairing of `E` at the projected points is the projection
to `𝕍(𝒪_X)` of the pairing of `f^* E` at `(e, e')`, through `𝒪_Y ≅ f^* 𝒪_X`. -/
theorem lift_totalSpacePullbackFst_comp_totalSpacePairing {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    lift ((Over.map f).map e ≫ totalSpacePullbackFst f E)
        ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E =
      (Over.map f).map (lift e e' ≫ totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
        (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _) :=
  -- both sides have the section `φ ∘ s` of the pairing of `f^* E` at `(e, e')`
  (totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)).injective
    ((totalSpaceHomEquiv_lift_totalSpacePullbackFst_comp_totalSpacePairing E f e e').trans
      (totalSpaceHomEquiv_map_totalSpacePairing_comp_totalSpacePullbackFst E f e e').symm)

/-- **Base change of the pairing.** For `f : Y ⟶ X`, the pairing
`𝕍(f^* E) ×_Y 𝕍((f^* E)^∨) ⟶ 𝕍(𝒪_Y)` of the pulled-back bundle, followed by the projection
`𝕍(𝒪_Y) ≅ 𝕍(f^* 𝒪_X) ⟶ 𝕍(𝒪_X)`, is the pairing of `E` composed with the projections
`𝕍(f^* E) ⟶ 𝕍(E)` and `𝕍((f^* E)^∨) ≅ 𝕍(f^* E^∨) ⟶ 𝕍(E^∨)` of the two factors. -/
theorem map_totalSpacePairing_comp_totalSpacePullbackFst :
    (Over.map f).map (totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
        (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _) =
      lift ((Over.map f).map (fst _ _) ≫ totalSpacePullbackFst f E)
        ((Over.map f).map (snd _ _ ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E := by
  have h := lift_totalSpacePullbackFst_comp_totalSpacePairing E f (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  exact h.symm

end BaseChange

section Nondegenerate

/-- Over the spectrum of a local ring, a nonzero section `s` of the pullback of `E` is detected by
a linear functional, since the pullback is free. -/
private theorem exists_comp_ne_zero_of_isLocalRing {R : CommRingCat.{u}} [IsLocalRing R]
    (q : Spec R ⟶ X) {s : 𝟙_ (Spec R).Modules ⟶ (Scheme.Modules.pullback q).obj E.obj}
    (hs : s ≠ 0) :
    ∃ φ : (Scheme.Modules.pullback q).obj E.obj ⟶ 𝟙_ (Spec R).Modules, s ≫ φ ≠ 0 := by
  let i := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E).symm ≪≫ (ObjectProperty.ι _).mapIso
    (isoFreeOfIsLocalRing ((FiniteLocallyFreeSheaf.pullback q).obj E) rfl)
  obtain ⟨j, hj⟩ := exists_comp_freeBicone_π_ne_zero (f := s ≫ i.hom)
    fun h ↦ hs ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h)
  exact ⟨i.hom ≫ (freeBicone _ _).π j, fun h ↦ hj ((Category.assoc _ _ _).trans h)⟩

/-- Over the spectrum of a field, a nonzero section of the pullback of `E` is a split
monomorphism, since the pullback is free. -/
private theorem isSplitMono_of_ne_zero_of_field {K : Type u} [Field K] (q : Spec (.of K) ⟶ X)
    {s : 𝟙_ (Spec (.of K)).Modules ⟶ (Scheme.Modules.pullback q).obj E.obj} (hs : s ≠ 0) :
    IsSplitMono s := by
  let i := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E).symm ≪≫ (ObjectProperty.ι _).mapIso
    (isoFreeOfIsLocalRing ((FiniteLocallyFreeSheaf.pullback q).obj E) rfl)
  have := isSplitMono_of_ne_zero_of_isField
    ((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K))
    (s := s ≫ i.hom) fun h ↦ hs ((Preadditive.IsIso.comp_right_eq_zero _ _).1 h)
  exact IsSplitMono.mk' ⟨i.hom ≫ retraction (s ≫ i.hom),
    (Category.assoc _ _ _).symm.trans (IsSplitMono.id _)⟩

/-- Pairing `e'` with a point `x` of `𝕍(E^∨∨)` is pairing the corresponding point of `𝕍(E)`,
under the biduality `E ≅ E^∨∨`, with `e'`. -/
private theorem lift_comp_map_evalIso_inv_comp_totalSpacePairing {T : Over X}
    (x : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual (dual E))))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift (x ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map (evalIso E).inv)) e' ≫ totalSpacePairing E =
      lift e' x ≫ totalSpacePairing (dual E) := by
  rw [← lift_comp_map_evalIso_hom_comp_totalSpacePairing, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

variable {R : CommRingCat.{u}} [IsLocalRing R] {q : Spec R ⟶ X}

/-- **Nondegeneracy of the pairing in the first variable**, over a local ring. For a local ring
`R` and a morphism `q : Spec R ⟶ X`, a point `e` of `𝕍(E)` over `Spec R` pairs to zero with every
point of `𝕍(E^∨)` over `Spec R` only if it is zero. In particular this holds on the fibre of
`𝕍(E)` over each point of `X`, and on its geometric points. -/
theorem forall_lift_comp_totalSpacePairing_eq_zero_iff_left
    (e : Over.mk q ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    (∀ e', lift e e' ≫ totalSpacePairing E = 0) ↔ e = 0 := by
  refine ⟨fun h ↦ ?_, fun h e' ↦ h ▸ lift_zero_left_comp_totalSpacePairing E e'⟩
  by_contra he
  have hs : totalSpaceHomEquiv E _ e ≠ 0 := by
    rwa [← totalSpaceHomAddEquiv_apply, ne_eq, AddEquivClass.map_eq_zero_iff]
  obtain ⟨φ, hφ⟩ := exists_comp_ne_zero_of_isLocalRing E q hs
  -- the section of `⟨e, e'⟩` for the point `e'` of the functional `φ` is `φ ∘ s`, up to `𝒪 ≅ q^* 𝒪`
  have h₀ := congrArg (totalSpaceHomAddEquiv (𝟙_ _) _) (h ((totalSpaceDualHomEquiv E _).symm φ))
  rw [map_zero, totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing,
    Equiv.apply_symm_apply, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at h₀
  exact hφ h₀

/-- **Nondegeneracy of the pairing in the second variable**, over a local ring. For a local ring
`R` and a morphism `q : Spec R ⟶ X`, a point `e'` of `𝕍(E^∨)` over `Spec R` pairs to zero with
every point of `𝕍(E)` over `Spec R` only if it is zero. -/
theorem forall_lift_comp_totalSpacePairing_eq_zero_iff_right
    (e' : Over.mk q ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    (∀ e, lift e e' ≫ totalSpacePairing E = 0) ↔ e' = 0 := by
  -- by symmetry under biduality, this is nondegeneracy in the first variable for `E^∨`
  rw [← forall_lift_comp_totalSpacePairing_eq_zero_iff_left (dual E) e']
  refine ⟨fun h x ↦ ?_, fun h e ↦ ?_⟩
  · rw [← lift_comp_map_evalIso_inv_comp_totalSpacePairing]
    exact h _
  · rw [← lift_comp_map_evalIso_hom_comp_totalSpacePairing]
    exact h _

variable {K : Type u} [Field K] {q : Spec (.of K) ⟶ X}

/-- **The pairing with a nonzero point is surjective**, over a field. For a field `K`, a morphism
`q : Spec K ⟶ X` and a nonzero point `e` of `𝕍(E)` over `Spec K`, every point of `𝕍(𝒪_X)` over
`Spec K` is `⟨e, e'⟩` for some point `e'` of `𝕍(E^∨)` over `Spec K`: on the fibre of `𝕍(E)` over
a point of `X`, and on its geometric points, the linear form `⟨e, -⟩` is nonzero. -/
theorem surjective_lift_comp_totalSpacePairing_left
    {e : Over.mk q ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)}
    (he : e ≠ 0) : Function.Surjective fun e' ↦ lift e e' ≫ totalSpacePairing E := by
  have hs : totalSpaceHomEquiv E _ e ≠ 0 := by
    rwa [← totalSpaceHomAddEquiv_apply, ne_eq, AddEquivClass.map_eq_zero_iff]
  have := isSplitMono_of_ne_zero_of_field E q hs
  -- for a retraction `φ` of the section `s` of `e`, the functional `c ∘ φ` pairs with `e` to `c`
  intro c
  refine ⟨(totalSpaceDualHomEquiv E _).symm (retraction (totalSpaceHomEquiv E _ e) ≫
    totalSpaceHomEquiv (𝟙_ _) _ c ≫ (Scheme.Modules.pullbackObjUnitIso (Over.mk q).hom).hom), ?_⟩
  apply (totalSpaceHomEquiv (𝟙_ _) _).injective
  dsimp only
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing, Equiv.apply_symm_apply]
  simp only [Category.assoc, IsSplitMono.id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The pairing with a nonzero point of the dual is surjective**, over a field. For a field `K`,
a morphism `q : Spec K ⟶ X` and a nonzero point `e'` of `𝕍(E^∨)` over `Spec K`, every point of
`𝕍(𝒪_X)` over `Spec K` is `⟨e, e'⟩` for some point `e` of `𝕍(E)` over `Spec K`. -/
theorem surjective_lift_comp_totalSpacePairing_right
    {e' : Over.mk q ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))}
    (he' : e' ≠ 0) : Function.Surjective fun e ↦ lift e e' ≫ totalSpacePairing E := by
  -- by symmetry under biduality, this is surjectivity in the first variable for `E^∨`
  intro c
  obtain ⟨x, hx⟩ := surjective_lift_comp_totalSpacePairing_left (dual E) he' c
  exact ⟨_, (lift_comp_map_evalIso_inv_comp_totalSpacePairing E x e').trans hx⟩

end Nondegenerate

end

end TauCeti.AlgebraicGeometry
