/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.InternalHom
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TautologicalLine
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.RankTwo
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The tautological sequences of a projective bundle

Let `W` be a vector bundle on a scheme `S`. On `π : P(W) → S`, which parametrizes line bundle
quotients of `W`, the universal quotient gives a short exact sequence `0 → 𝒦 → π^* W → 𝒪(1) → 0` in
which `𝒦` is a vector bundle.

The bundle of lines in a vector bundle `V` is `P(V^∨)`. Its tautological line is `𝒪(1)^∨ ⊂ π^* V`,
and the quotient `𝒬 = π^* V / 𝒪(1)^∨` is a vector bundle, of rank `n` if `V` has rank `n + 1`: the
sequence `0 → 𝒪(1)^∨ → π^* V → 𝒬 → 0` is the dual of the first one for `W = V^∨`. If `V` has rank
two, then `𝒬` is a line bundle and `𝓗om(𝒪(1)^∨, 𝒬) ≅ (𝒪(1)^∨)^{-2} ⊗ π^* det V`.

## Main declarations

* `projectiveBundle.shortExact_universalQuotient`: the sequence `0 → 𝒦 → π^* W → 𝒪(1) → 0`;
* `projectiveBundle.isFiniteLocallyFree_kernel_universalQuotient`: `𝒦` is a vector bundle;
* `projectiveBundle.isFiniteLocallyFree_cokernel_tautologicalLineInclusion`: the quotient of
  `π^* (W^∨)` by `𝒪(1)^∨` on `P(W)` is a vector bundle;
* `projectiveBundle.isFiniteLocallyFree_cokernel_tautologicalLineInclusionOfDual`: `𝒬` is a vector
  bundle, without a hypothesis on the rank of `V`;
* `projectiveBundle.tautologicalLineQuotientOfDual`: the vector bundle `𝒬` of rank `n`, for `V` of
  rank `n + 1`, with the projection `projectiveBundle.tautologicalLineQuotientOfDualπ`;
* `projectiveBundle.shortExact_tautologicalLineQuotientOfDual`: the sequence
  `0 → 𝒪(1)^∨ → π^* V → 𝒬 → 0`;
* `projectiveBundle.ihomTautologicalLineQuotientOfDualIso`: for `V` of rank two, the isomorphism
  `𝓗om(𝒪(1)^∨, 𝒬) ≅ (𝒪(1)^∨)^{-2} ⊗ π^* ⋀² V`, computed on sections by
  `projectiveBundle.contraction_app_ihomTautologicalLineQuotientOfDualIso_hom_app` and, for the
  inverse, `projectiveBundle.contraction_app_eq_of_ihomTautologicalLineQuotientOfDualIso_inv_app`,
  and characterized by `projectiveBundle.eq_ihomTautologicalLineQuotientOfDualIso_hom`.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics 149,
  Cambridge University Press, 2003, Section 3.3: the tautological sequence on a Grassmannian.
  Section 4.2: for `V` of rank two, `Ω = 𝓗om(𝒬, 𝒪(-1)) ≅ 𝒪(-2) ⊗ π^* ⋀² (V^∨)`, which is the dual of
  the formula here.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

variable {S : Scheme.{u}}

/-! ### The bundle of quotients -/

/-- The sequence `0 → 𝒦 → π^* E → 𝒪(1) → 0` on `P(E)`, where `𝒦` is the kernel of the universal
quotient, is short exact. -/
theorem shortExact_universalQuotient (E : S.Modules) [E.IsQuasicoherent] :
    (ShortComplex.mk (kernel.ι (universalQuotient S E)) (universalQuotient S E)
      (kernel.condition _)).ShortExact :=
  TauCeti.kernelSequence_shortExact _

/-- The kernel of the universal quotient of a vector bundle is a vector bundle. -/
theorem isFiniteLocallyFree_kernel_universalQuotient (F : FiniteLocallyFreeSheaf S) :
    Scheme.Modules.isFiniteLocallyFree _ (kernel (universalQuotient S F.obj)) :=
  (shortExact_universalQuotient F.obj).isFiniteLocallyFree_X₁
    (Scheme.Modules.isFiniteLocallyFree_pullback _ F.property)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (twistingSheaf S F.obj 1)).property

/-! ### The bundle of lines -/

/-- The cokernel of the inclusion `𝒪(1)^∨ ⟶ π^* (F^∨)` on `P(F)` is a vector bundle: it is the dual
of the kernel of the universal quotient. -/
theorem isFiniteLocallyFree_cokernel_tautologicalLineInclusion (F : FiniteLocallyFreeSheaf S) :
    Scheme.Modules.isFiniteLocallyFree _ (cokernel (tautologicalLineInclusion F)) := by
  have h := Scheme.Modules.shortExact_pre_app (shortExact_universalQuotient F.obj)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (twistingSheaf S F.obj 1)).property
    (𝟙_ (projectiveBundle S F.obj).Modules)
  -- The inclusion is the dual of the universal quotient, up to isomorphisms of source and target.
  let e : cokernel (tautologicalLineInclusion F) ≅
      cokernel ((pre (universalQuotient S F.obj)).app (𝟙_ (projectiveBundle S F.obj).Modules)) :=
    cokernel.mapIso _ _ (eqToIso (twistingSheaf S F.obj 1).dual_obj)
      (eqToIso (congrArg (Scheme.Modules.pullback _).obj (dual_obj F)) ≪≫
        pullbackInternalDualIso _ F)
      (tautologicalLineInclusion_comp_pullbackInternalDualIso_hom F)
  -- The dual sequence identifies that cokernel with the dual of the kernel `𝒦`.
  let e' := (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel
  exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso (e ≪≫ e').symm
    (dual ⟨_, isFiniteLocallyFree_kernel_universalQuotient F⟩).property

/-- The quotient of `π^* F` by the tautological line `𝒪(1)^∨` on the bundle `P(F^∨)` of lines in `F`
is a vector bundle. -/
theorem isFiniteLocallyFree_cokernel_tautologicalLineInclusionOfDual
    (F : FiniteLocallyFreeSheaf S) :
    Scheme.Modules.isFiniteLocallyFree _ (cokernel (tautologicalLineInclusionOfDual F)) :=
  (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
    (cokernel.mapIso _ _ (Iso.refl _)
      ((Scheme.Modules.pullback _).mapIso
        ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso (evalIso F).symm))
      (by simp [tautologicalLineInclusionOfDual_def]))
    (isFiniteLocallyFree_cokernel_tautologicalLineInclusion (dual F))

variable {n : ℕ} (V : FixedRank S (n + 1))

/-- For `V` of rank `n + 1`, the quotient `𝒬` of `π^* V` by the tautological line on the bundle
`P(V^∨)` of lines in `V`, as a vector bundle of rank `n`. The projection from `π^* V` is
`tautologicalLineQuotientOfDualπ`. -/
def tautologicalLineQuotientOfDual : FixedRank (projectiveBundle S (dual V.obj).obj) n :=
  ⟨⟨_, isFiniteLocallyFree_cokernel_tautologicalLineInclusionOfDual V.obj⟩,
    (isConstantRank_iff _ n).2 fun x ↦ by
      have h := rank_apply_of_shortExact
        (E := (InvertibleSheaf.toFiniteLocallyFree _).obj (twistingSheaf S (dual V.obj).obj 1).dual)
        (F := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback _ V.obj.property⟩)
        (G := ⟨_, isFiniteLocallyFree_cokernel_tautologicalLineInclusionOfDual V.obj⟩)
        (TauCeti.cokernelSequence_shortExact (tautologicalLineInclusionOfDual V.obj)) x
      rw [rank_mk_pullback_obj_apply, V.rank_apply,
        InvertibleSheaf.rank_toFiniteLocallyFree_apply] at h
      omega⟩

/-- The underlying sheaf of `tautologicalLineQuotientOfDual V` is the cokernel of the inclusion of
the tautological line. -/
@[simp]
theorem tautologicalLineQuotientOfDual_obj_obj :
    (tautologicalLineQuotientOfDual V).obj.obj = cokernel (tautologicalLineInclusionOfDual V.obj) :=
  (rfl)

/-- The projection `π^* V ⟶ 𝒬` onto the quotient by the tautological line. -/
def tautologicalLineQuotientOfDualπ :
    (Scheme.Modules.pullback (projection S (dual V.obj).obj)).obj V.obj.obj ⟶
      (tautologicalLineQuotientOfDual V).obj.obj :=
  -- The underlying sheaf of `𝒬` is this cokernel by definition.
  cokernel.π (tautologicalLineInclusionOfDual V.obj)

/-- `tautologicalLineQuotientOfDualπ` is the projection to the cokernel of the inclusion of the
tautological line, up to the identification `tautologicalLineQuotientOfDual_obj_obj`. -/
theorem tautologicalLineQuotientOfDualπ_def :
    tautologicalLineQuotientOfDualπ V = cokernel.π (tautologicalLineInclusionOfDual V.obj) ≫
      eqToHom (tautologicalLineQuotientOfDual_obj_obj V).symm :=
  (Category.comp_id _).symm

/-- The projection `π^* V ⟶ 𝒬` is zero on the tautological line. -/
@[reassoc (attr := simp)]
theorem tautologicalLineInclusionOfDual_tautologicalLineQuotientOfDualπ :
    tautologicalLineInclusionOfDual V.obj ≫ tautologicalLineQuotientOfDualπ V = 0 :=
  cokernel.condition _

/-- The sequence `0 → 𝒪(1)^∨ → π^* V → 𝒬 → 0` on the bundle `P(V^∨)` of lines in `V`, where `𝒬` is
the quotient by the tautological line, is short exact. -/
theorem shortExact_tautologicalLineQuotientOfDual :
    (ShortComplex.mk (tautologicalLineInclusionOfDual V.obj) (tautologicalLineQuotientOfDualπ V)
      (tautologicalLineInclusionOfDual_tautologicalLineQuotientOfDualπ V)).ShortExact :=
  -- By definition this is the cokernel sequence of the inclusion.
  TauCeti.cokernelSequence_shortExact (tautologicalLineInclusionOfDual V.obj)

instance : Epi (tautologicalLineQuotientOfDualπ V) :=
  (shortExact_tautologicalLineQuotientOfDual V).epi_g

/-! ### The bundle of lines in a bundle of rank two -/

section RankTwo

open Scheme.Modules (tmulRight exteriorPowerSections)

variable (V : FixedRank S 2)

/-- The tautological line `𝒪(1)^∨` on the bundle `P(V^∨)` of lines in `V`. -/
local notation "𝒪(-1)" => InvertibleSheaf.dual (twistingSheaf S
  (ObjectProperty.FullSubcategory.obj (dual (ObjectProperty.FullSubcategory.obj V))) 1)

/-- The pullback `π^*` along the projection `π : P(V^∨) ⟶ S`, followed by a module on `S`. -/
local notation "π^*" => Functor.obj (Scheme.Modules.pullback
  (projection S (ObjectProperty.FullSubcategory.obj (dual (ObjectProperty.FullSubcategory.obj V)))))

/-- For `V` of rank two, the isomorphism `𝓗om(𝒪(1)^∨, 𝒬) ≅ (𝒪(1)^∨)^{-2} ⊗ π^* ⋀² V` on the bundle
`P(V^∨)` of lines in `V`, where `𝒬` is the quotient of `π^* V` by the tautological line `𝒪(1)^∨`.
Here `⋀² V` is the module underlying `det V` (`determinant_obj_obj`). The value at `φ`, contracted
with sections `s'` and `s` of `𝒪(1)^∨`, is the section of `π^* ⋀² V` corresponding to `s ∧ v`, for
any lift `v` of `φ(s')` to `π^* V`
(`contraction_app_ihomTautologicalLineQuotientOfDualIso_hom_app`). -/
def ihomTautologicalLineQuotientOfDualIso :
    (ihom 𝒪(-1).obj).obj (tautologicalLineQuotientOfDual V).obj.obj ≅
      (𝒪(-1).tensorZPow (-2)).obj ⊗ π^* ((Scheme.Modules.exteriorPower 2).obj V.obj.obj) :=
  InvertibleSheaf.ihomIsoOfShortExact
    (M := ⟨(tautologicalLineQuotientOfDual V).obj.obj,
      (isInvertible_iff_forall_rank_eq_one _).2 (tautologicalLineQuotientOfDual V).rank_apply⟩)
    (shortExact_tautologicalLineQuotientOfDual V)
    (Scheme.Modules.pullbackExteriorPowerIso _ 2 V.obj.obj).symm

/-- If `v` lifts `φ(s')`, contracting `ihomTautologicalLineQuotientOfDualIso V φ` with `s'` and then
with `s` gives the image of `s ∧ v` under `⋀² (π^* V) ≅ π^* ⋀² V`. -/
theorem contraction_app_ihomTautologicalLineQuotientOfDualIso_hom_app
    {U : (projectiveBundle S (dual V.obj).obj).Opens} (s s' : Γ(𝒪(-1).obj, U))
    (φ : Γ((ihom 𝒪(-1).obj).obj (tautologicalLineQuotientOfDual V).obj.obj, U))
    (v : Γ(π^* V.obj.obj, U))
    (hφ : (tautologicalLineQuotientOfDualπ V).app U v =
      ((ihom.ev 𝒪(-1).obj).app _).app U (tmulRight _ φ s')) :
    (𝒪(-1).tensorZPowNegTwoContraction _).hom.app U
        (tmulRight _ (tmulRight _ ((ihomTautologicalLineQuotientOfDualIso V).hom.app U φ) s') s) =
      (Scheme.Modules.pullbackExteriorPowerIso _ 2 V.obj.obj).inv.app U
        (exteriorPowerSections _ U 2
          (ModuleCat.exteriorPower.mk ![(tautologicalLineInclusionOfDual V.obj).app U s, v])) :=
  -- By definition the comparison is `ihomIsoOfShortExact` for the tautological sequence.
  InvertibleSheaf.contraction_app_ihomIsoOfShortExact_hom_app
    (M := ⟨(tautologicalLineQuotientOfDual V).obj.obj, _⟩) _ _ s s' φ v hφ

/-- If `φ` corresponds to `t` under `ihomTautologicalLineQuotientOfDualIso V` and `v` lifts `φ(s')`,
then contracting `t` with `s'` and then with `s` gives the image of `s ∧ v` under
`⋀² (π^* V) ≅ π^* ⋀² V`. -/
theorem contraction_app_eq_of_ihomTautologicalLineQuotientOfDualIso_inv_app
    {U : (projectiveBundle S (dual V.obj).obj).Opens} (s s' : Γ(𝒪(-1).obj, U))
    (t : Γ((𝒪(-1).tensorZPow (-2)).obj ⊗ π^* ((Scheme.Modules.exteriorPower 2).obj V.obj.obj), U))
    (v : Γ(π^* V.obj.obj, U))
    (ht : (tautologicalLineQuotientOfDualπ V).app U v = ((ihom.ev 𝒪(-1).obj).app _).app U
      (tmulRight _ ((ihomTautologicalLineQuotientOfDualIso V).inv.app U t) s')) :
    (𝒪(-1).tensorZPowNegTwoContraction _).hom.app U (tmulRight _ (tmulRight _ t s') s) =
      (Scheme.Modules.pullbackExteriorPowerIso _ 2 V.obj.obj).inv.app U
        (exteriorPowerSections _ U 2
          (ModuleCat.exteriorPower.mk ![(tautologicalLineInclusionOfDual V.obj).app U s, v])) := by
  rw [← contraction_app_ihomTautologicalLineQuotientOfDualIso_hom_app V s s' _ v ht,
    Iso.modules_inv_hom_id_app_apply]

/-- The contraction formula characterizes `ihomTautologicalLineQuotientOfDualIso`: a morphism
`𝓗om(𝒪(1)^∨, 𝒬) ⟶ (𝒪(1)^∨)^{-2} ⊗ π^* ⋀² V` satisfying it on the sections over every affine open is
the comparison. -/
theorem eq_ihomTautologicalLineQuotientOfDualIso_hom
    (ψ : (ihom 𝒪(-1).obj).obj (tautologicalLineQuotientOfDual V).obj.obj ⟶
      (𝒪(-1).tensorZPow (-2)).obj ⊗ π^* ((Scheme.Modules.exteriorPower 2).obj V.obj.obj))
    (hψ : ∀ U : (projectiveBundle S (dual V.obj).obj).Opens, IsAffineOpen U →
      ∀ (s s' : Γ(𝒪(-1).obj, U))
        (φ : Γ((ihom 𝒪(-1).obj).obj (tautologicalLineQuotientOfDual V).obj.obj, U))
        (v : Γ(π^* V.obj.obj, U)),
        (tautologicalLineQuotientOfDualπ V).app U v =
          ((ihom.ev 𝒪(-1).obj).app _).app U (tmulRight _ φ s') →
        (𝒪(-1).tensorZPowNegTwoContraction _).hom.app U
            (tmulRight _ (tmulRight _ (ψ.app U φ) s') s) =
          (Scheme.Modules.pullbackExteriorPowerIso _ 2 V.obj.obj).inv.app U
            (exteriorPowerSections _ U 2 (ModuleCat.exteriorPower.mk
              ![(tautologicalLineInclusionOfDual V.obj).app U s, v]))) :
    ψ = (ihomTautologicalLineQuotientOfDualIso V).hom :=
  -- By definition the comparison is `ihomIsoOfShortExact` for the tautological sequence.
  InvertibleSheaf.eq_ihomIsoOfShortExact_hom
    (M := ⟨(tautologicalLineQuotientOfDual V).obj.obj, _⟩) _ _ ψ hψ

end RankTwo

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
