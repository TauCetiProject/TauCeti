/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.InternalHom
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Homomorphisms from the sub to the quotient of a rank-two extension

Let `0 → L → E → M → 0` be a short exact sequence of `𝒪_X`-modules on a scheme `X`, with `L` and
`M` line bundles. Then `L ⊗ M ≅ ⋀² E` by `l ⊗ g(z) ↦ f(l) ∧ z`, and hence
`𝓗om(L, M) ≅ L^{-2} ⊗ ⋀² E`. For the tautological line `L` on the bundle of lines in a rank-two
bundle, `𝓗om(L, M)` is the relative tangent line, and this is the classical formula for it.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exteriorPowerTwoShortExactIso`: the isomorphism
  `L ⊗ M ≅ ⋀² E`, computed on sections by `exteriorPowerTwoShortExactIso_hom_app` and
  `exteriorPowerTwoShortExactIso_inv_app` and characterized by
  `eq_exteriorPowerTwoShortExactIso_hom`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.ihomIsoOfShortExact`: the isomorphism
  `𝓗om(L, M) ≅ L^{-2} ⊗ N` for a module `N ≅ ⋀² E`, computed on sections by
  `contraction_app_ihomIsoOfShortExact_hom_app` and, for the inverse,
  `contraction_app_eq_of_ihomIsoOfShortExact_inv_app`, and characterized by
  `eq_ihomIsoOfShortExact_hom`;
  `ihomIsoOfShortExact_trans` changes `N` along an isomorphism.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics 149,
  Cambridge University Press, 2003, Proposition (3.3.5)(a): the tangent bundle of a Grassmannian is
  `𝓗om(R, Q)` for the tautological sequence `0 → R → E → Q → 0`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

variable {L M : InvertibleSheaf X} {N N' E : X.Modules} {f : L.obj ⟶ E} {g : E ⟶ M.obj}
  {hz : f ≫ g = 0} (h : (ShortComplex.mk f g hz).ShortExact)

/-- The identification `⋀¹ A ≅ A` in `X.Modules`. -/
private def _root_.AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso (A : X.Modules) :
    D[1,A] ≅ A :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app A

/-- For a short exact sequence `0 → L → E → M → 0` with `L` and `M` line bundles, the isomorphism
`L ⊗ M ≅ ⋀² E` sending `l ⊗ g(z)` to `f(l) ∧ z` (`exteriorPowerTwoShortExactIso_hom_app`). -/
def exteriorPowerTwoShortExactIso : L.obj ⊗ M.obj ≅ D[2,E] :=
  (exteriorPowerOneIso L.obj ⊗ᵢ exteriorPowerOneIso M.obj).symm ≪≫
    FiniteLocallyFreeSheaf.exteriorPowerShortExactIso
      (E := (toFixedRankOne X).obj L) (G := (toFixedRankOne X).obj M) h

/-- `exteriorPowerTwoShortExactIso` sends `l ⊗ g(z)` to `f(l) ∧ z`. -/
@[simp↓] -- Apply the determinant formula before converting the wedge to `exteriorPowerMk`.
theorem exteriorPowerTwoShortExactIso_hom_app {U : X.Opens} (l : Γ(L.obj, U)) (z : Γ(E, U)) :
    (exteriorPowerTwoShortExactIso h).hom.app U (tmulRight L.obj (g.app U z) l) =
      E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z]) := by
  -- The components of `exteriorPowerOneIso` are those of `SheafOfModules.exteriorPowerOneIso`.
  have hL : (exteriorPowerOneIso L.obj).inv.app U l =
      L.obj.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk ![l]) :=
    exteriorPowerOneIso_inv_app_apply L.obj U l
  have hg : ![g.app U z] = g.app U ∘ ![z] := FinVec.map_eq (g.app U) ![z]
  have hM : (exteriorPowerOneIso M.obj).inv.app U (g.app U z) =
      M.obj.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk (g.app U ∘ ![z])) :=
    (exteriorPowerOneIso_inv_app_apply M.obj U (g.app U z)).trans
      (congrArg (fun v ↦ M.obj.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk v)) hg)
  have ht := tensorHom_app_tmulRight _ (exteriorPowerOneIso L.obj).inv
    (exteriorPowerOneIso M.obj).inv (g.app U z) l
  rw [hL, hM] at ht
  -- The cast in `Fin.append_left_eq_cons` is between equal numerals, so it is the identity.
  have hm : Fin.append (f.app U ∘ ![l]) ![z] = ![f.app U l, z] :=
    Fin.append_left_eq_cons _ _
  -- By definition the isomorphism is the inverse in `ht` followed by the determinant comparison of
  -- `E`, and `toFixedRankOne` does not change the underlying sheaves.
  refine (congrArg _ ht).trans ((FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_hom_app
    (E := (toFixedRankOne X).obj L) (G := (toFixedRankOne X).obj M) h ![l] ![z]).trans ?_)
  exact congrArg (fun v ↦ E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk v)) hm

/-- The inverse of `exteriorPowerTwoShortExactIso` sends `f(l) ∧ z` to `l ⊗ g(z)`. -/
@[simp↓] -- Apply the inverse formula before converting the wedge to `exteriorPowerMk`.
theorem exteriorPowerTwoShortExactIso_inv_app {U : X.Opens} (l : Γ(L.obj, U)) (z : Γ(E, U)) :
    (exteriorPowerTwoShortExactIso h).inv.app U
        (E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z])) =
      tmulRight L.obj (g.app U z) l := by
  rw [← exteriorPowerTwoShortExactIso_hom_app h l z, Iso.modules_hom_inv_id_app_apply]

/-- The wedge formula characterizes `exteriorPowerTwoShortExactIso`: a morphism `L ⊗ M ⟶ ⋀² E`
satisfying it on the sections over every affine open is the comparison. -/
theorem eq_exteriorPowerTwoShortExactIso_hom (φ : L.obj ⊗ M.obj ⟶ D[2,E])
    (hφ : ∀ U : X.Opens, IsAffineOpen U → ∀ (l : Γ(L.obj, U)) (z : Γ(E, U)),
      φ.app U (tmulRight L.obj (g.app U z) l) =
        E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z])) :
    φ = (exteriorPowerTwoShortExactIso h).hom :=
  tensor_hom_ext_of_isAffineOpen fun U hU l m ↦ by
    obtain ⟨z, rfl⟩ : ∃ z, g.app U z = m :=
      (shortExact_map_sectionsFunctor h hU).moduleCat_surjective_g m
    exact (hφ U hU l z).trans (exteriorPowerTwoShortExactIso_hom_app h l z).symm

/-- **Homomorphisms from the subsheaf to the quotient.** For a short exact sequence
`0 → L → E → M → 0` with `L` and `M` line bundles, and an isomorphism `d : ⋀² E ≅ N`, the
isomorphism `𝓗om(L, M) ≅ L^{-2} ⊗ N` obtained from `exteriorPowerTwoShortExactIso` and `d`. After
contraction it is `l ⊗ l' ⊗ φ ↦ d(f(l) ∧ z)` for any lift `z` of `φ(l')`
(`contraction_app_ihomIsoOfShortExact_hom_app`). -/
def ihomIsoOfShortExact (d : D[2,E] ≅ N) :
    (ihom L.obj).obj M.obj ≅ (L.tensorZPow (-2)).obj ⊗ N :=
  ihomIsoOfTensorIso (exteriorPowerTwoShortExactIso h ≪≫ d)

/-- `ihomIsoOfShortExact` is `ihomIsoOfTensorIso` for the isomorphism `L ⊗ M ≅ ⋀² E ≅ N`. -/
theorem ihomIsoOfShortExact_def (d : D[2,E] ≅ N) :
    ihomIsoOfShortExact h d = ihomIsoOfTensorIso (exteriorPowerTwoShortExactIso h ≪≫ d) :=
  (rfl)

/-- Composing `d : ⋀² E ≅ N` with an isomorphism `e : N ≅ N'` composes `ihomIsoOfShortExact h d`
with `L^{-2} ⊗ e`. -/
theorem ihomIsoOfShortExact_trans (d : D[2,E] ≅ N) (e : N ≅ N') :
    ihomIsoOfShortExact h (d ≪≫ e) =
      ihomIsoOfShortExact h d ≪≫ whiskerLeftIso (L.tensorZPow (-2)).obj e := by
  rw [ihomIsoOfShortExact_def, ihomIsoOfShortExact_def, ← Iso.trans_assoc, ihomIsoOfTensorIso_trans]

/-- If `z` lifts `φ(l')`, contracting `ihomIsoOfShortExact h d φ` with `l'` and then with `l` gives
the image of `f(l) ∧ z` under `d : ⋀² E ≅ N`. -/
theorem contraction_app_ihomIsoOfShortExact_hom_app (d : D[2,E] ≅ N) {U : X.Opens}
    (l l' : Γ(L.obj, U)) (φ : Γ((ihom L.obj).obj M.obj, U)) (z : Γ(E, U))
    (hφ : g.app U z = ((ihom.ev L.obj).app M.obj).app U (tmulRight L.obj φ l')) :
    (tensorZPowNegTwoContraction L N).hom.app U
        (tmulRight L.obj (tmulRight L.obj ((ihomIsoOfShortExact h d).hom.app U φ) l') l) =
      d.hom.app U (E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z])) := by
  rw [ihomIsoOfShortExact_def, contraction_app_ihomIsoOfTensorIso_hom_app, ← hφ, Iso.trans_hom,
    Hom.comp_app, ConcreteCategory.comp_apply, exteriorPowerTwoShortExactIso_hom_app]

/-- If `φ` corresponds to `t` under `ihomIsoOfShortExact h d` and `z` lifts `φ(l')`, then
contracting `t` with `l'` and then with `l` gives the image of `f(l) ∧ z` under
`d : ⋀² E ≅ N`. -/
theorem contraction_app_eq_of_ihomIsoOfShortExact_inv_app (d : D[2,E] ≅ N) {U : X.Opens}
    (l l' : Γ(L.obj, U)) (t : Γ((L.tensorZPow (-2)).obj ⊗ N, U)) (z : Γ(E, U))
    (ht : g.app U z = ((ihom.ev L.obj).app M.obj).app U
      (tmulRight L.obj ((ihomIsoOfShortExact h d).inv.app U t) l')) :
    (tensorZPowNegTwoContraction L N).hom.app U (tmulRight L.obj (tmulRight L.obj t l') l) =
      d.hom.app U (E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z])) := by
  rw [← contraction_app_ihomIsoOfShortExact_hom_app h d l l' _ z ht,
    Iso.modules_inv_hom_id_app_apply]

/-- The contraction formula characterizes `ihomIsoOfShortExact`: a morphism
`𝓗om(L, M) ⟶ L^{-2} ⊗ N` satisfying it on the sections over every affine open is the comparison. -/
theorem eq_ihomIsoOfShortExact_hom (d : D[2,E] ≅ N)
    (ψ : (ihom L.obj).obj M.obj ⟶ (L.tensorZPow (-2)).obj ⊗ N)
    (hψ : ∀ U : X.Opens, IsAffineOpen U →
      ∀ (l l' : Γ(L.obj, U)) (φ : Γ((ihom L.obj).obj M.obj, U)) (z : Γ(E, U)),
        g.app U z = ((ihom.ev L.obj).app M.obj).app U (tmulRight L.obj φ l') →
        (tensorZPowNegTwoContraction L N).hom.app U
            (tmulRight L.obj (tmulRight L.obj (ψ.app U φ) l') l) =
          d.hom.app U
            (E.exteriorPowerSections U 2 (ModuleCat.exteriorPower.mk ![f.app U l, z]))) :
    ψ = (ihomIsoOfShortExact h d).hom := by
  rw [ihomIsoOfShortExact_def]
  refine eq_ihomIsoOfTensorIso_hom _ ψ (tensor_tensor_hom_ext_of_isAffineOpen fun U hU l l' φ ↦ ?_)
  obtain ⟨z, hz⟩ : ∃ z, g.app U z = ((ihom.ev L.obj).app M.obj).app U (tmulRight L.obj φ l') :=
    (shortExact_map_sectionsFunctor h hU).moduleCat_surjective_g _
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight]
  rw [hψ U hU l l' φ z hz, ← contraction_app_ihomIsoOfShortExact_hom_app h d l l' φ z hz,
    ihomIsoOfShortExact_def, contraction_app_ihomIsoOfTensorIso_hom_app]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
