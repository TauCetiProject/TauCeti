/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.CategoryTheory.Monoidal.CommMon

/-!
# Functoriality of the algebra of regular functions

A scheme `p : V ⟶ X` over `X` has a commutative `𝒪ₓ`-algebra of regular functions, carried by
the actual pushforward `p_* 𝒪_V` (`AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebra`).
This file makes that algebra contravariantly functorial in schemes over `X`: a morphism
`g : V ⟶ W` over `X` pulls back regular functions, giving a morphism of `𝒪ₓ`-algebras
`q_* 𝒪_W ⟶ p_* 𝒪_V`.

The morphism of algebras is the pushforward along `q` of the unit `𝒪_W ⟶ g_* 𝒪_V` of the
function algebra of `g`, transported along the identification `q_* g_* ≅ (g ≫ q)_* = p_*` of lax
monoidal functors, using Mathlib's `Functor.mapCommMon` and `Functor.mapCommMonNatTrans`. The
comparison `f_* (q_* 𝒪_T) ≅ (q ≫ f)_* 𝒪_T` of function algebras over two bases, through which
relative spectra over `Y` and over `X` are related under base change, is natural in `T`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap g h`: the morphism of function
  algebras `q_* 𝒪_W ⟶ p_* 𝒪_V` induced by `g : V ⟶ W` with `h : g ≫ q = p`;
* `AlgebraicGeometry.Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply`: on
  sections over `U`, it is the map `Γ(W, q⁻¹ U) ⟶ Γ(V, p⁻¹ U)` induced by `g`;
* `AlgebraicGeometry.Scheme.Hom.isIso_pushforwardStructureAlgebraMap_iff`: it is an isomorphism
  exactly when `g` is an isomorphism on functions over the preimage of every open of `X`;
* `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom`:
  on global sections, it is `g.appTop : Γ(W, ⊤) ⟶ Γ(V, ⊤)`;
* `AlgebraicGeometry.Scheme.Hom.freeHomPushforwardEquiv_comp`: the description of module maps
  from a free sheaf to `q_* 𝒪_W` as families of global functions on `W` is natural in `W`;
* `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_id` and
  `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_comp`: functoriality;
* `AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map`: under the
  pullback-pushforward adjunction, pulling back a linear functional `q^* M ⟶ 𝒪_W` along `g`
  corresponds to composing its transpose `M ⟶ q_* 𝒪_W` with pullback of regular functions;
* `AlgebraicGeometry.Scheme.Hom.globalSectionsSmul_pushforwardStructureAlgebraMap`: it is linear
  over global functions, multiplication by `c` on `q_* 𝒪_W` matching multiplication by `g^♯ c` on
  `p_* 𝒪_V`;
* `AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_tensorHom_mul`: the
  multiplication of `q_* 𝒪_W` is bilinear over the global functions of `W`, and
  `AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one` and
  `AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_zero` push forward
  multiplication by `1` and by `0`;
* `AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_naturality`: the
  comparison `f_* (q_* 𝒪_T) ≅ (q ≫ f)_* 𝒪_T` of function algebras is natural in `T`;
* `TauCeti.AlgebraicGeometry.overFunctions X`: the function-algebra functor `q ↦ q_* 𝒪_T` on all
  schemes over `X`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §1.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti

universe u

noncomputable section

variable {X V W : Scheme.{u}} {p : V ⟶ X} {q : W ⟶ X}

/-- The morphism of function algebras `q_* 𝒪_W ⟶ p_* 𝒪_V` induced by a morphism `g : V ⟶ W` of
schemes over `X`: pullback of regular functions along `g`. It is the pushforward along `q` of
the unit `𝒪_W ⟶ g_* 𝒪_V` of the function algebra of `g`, followed by the identification
`q_* g_* ≅ (g ≫ q)_* = p_*` of lax monoidal functors. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap (g : V ⟶ W)
    (h : g ≫ q = p) : q.pushforwardStructureAlgebra ⟶ p.pushforwardStructureAlgebra :=
  (Scheme.Modules.pushforward q).mapCommMon.map
      (default : CommMon.trivial W.Modules ⟶ g.pushforwardStructureAlgebra) ≫
    Functor.mapCommMonCompIso.inv.app (CommMon.trivial V.Modules) ≫
    (Functor.mapCommMonNatTrans (Scheme.Modules.pushforwardComp g q).hom).app _ ≫
    (Functor.mapCommMonNatTrans (Scheme.Modules.pushforwardCongr h).hom).app _

/-- As a morphism of modules, the morphism of function algebras induced by `g` is the
pushforward along `q` of the map `𝒪_W ⟶ g_* 𝒪_V` given by `g` on sections, followed by the
identification `q_* g_* ≅ (g ≫ q)_* = p_*`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_hom (g : V ⟶ W)
    (h : g ≫ q = p) :
    (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom =
      (Scheme.Modules.pushforward q).map
          (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp g q).hom.app _ ≫
          (Scheme.Modules.pushforwardCongr h).hom.app _ := by
  unfold Scheme.Hom.pushforwardStructureAlgebraMap Scheme.Hom.pushforwardStructureAlgebra
  simp only [CommMon.comp_hom, Functor.mapCommMonNatTrans_app_hom_hom,
    Functor.mapCommMonCompIso_inv_app_hom_hom]
  exact congrArg (· ≫ _)
    ((Scheme.Modules.pushforward q).congr_map (Scheme.Hom.pushforwardStructureAlgebra_one g))

/-- On sections over an open `U` of the base, the morphism of function algebras induced by `g`
is the pullback `Γ(W, q⁻¹ U) ⟶ Γ(V, p⁻¹ U)` of regular functions along `g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply
    (g : V ⟶ W) (h : g ≫ q = p) (U : X.Opens) (x : Γ(q.pushforwardStructureAlgebra.X, U)) :
    CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) U x =
      (p.pushforwardStructureAlgebraSectionsRingEquiv U).symm
        (g.appLE (q ⁻¹ᵁ U) (p ⁻¹ᵁ U) (by subst h; exact le_rfl)
          (q.pushforwardStructureAlgebraSectionsRingEquiv U x)) := by
  rw [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply,
    CommMon.sectionsAlgHom_apply, Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- On sections over `U`, `pushforwardComp` is the identity, `pushforwardCongr` is the
  -- restriction `Γ(V, (g ≫ q)⁻¹ U) ⟶ Γ(V, p⁻¹ U)` of the structure sheaf, and
  -- `unitToPushforwardObjUnit` is `g.app (q⁻¹ U)`; their composite is `appLE` by definition.
  rfl

/-- Under the identification of iterated and composite direct images, multiplying a
section by a function on the intermediate scheme acts through the induced
map of function algebras on the base. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardComp_app_smul
    {Y Z : Scheme.{u}} (p : Y ⟶ X) (g : Z ⟶ Y)
    (N : Z.Modules) {U : X.Opens}
    {r : Z ⟶ X} (w : g ≫ p = r) (x : Γ(p.pushforwardStructureAlgebra.X, U)) (s : Γ(N, r ⁻¹ᵁ U)) :
    let e := (Scheme.Modules.pushforwardComp g p).app N ≪≫ (Scheme.Modules.pushforwardCongr w).app N
    let t : Γ((Scheme.Modules.pushforward g).obj N, p ⁻¹ᵁ U) :=
      N.presheaf.map (homOfLE (show g ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ r ⁻¹ᵁ U by
        rw [← w, Scheme.Hom.comp_preimage])).op s
    e.hom.app U (p.pushforwardStructureAlgebraSectionsRingEquiv U x • t) =
      r.pushforwardStructureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g w) U x) • s := by
  subst r
  dsimp only
  erw [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    Scheme.Hom.appLE_eq_app g, Scheme.Modules.pushforwardCongr_refl]
  erw [N.presheaf.map_id (Opposite.op (g ⁻¹ᵁ (p ⁻¹ᵁ U)))]
  -- On sections the composition isomorphism and the reflexive transport act by identity.
  exact TauCeti.AlgebraicGeometry.pushforward_obj_smul g N
    (p.pushforwardStructureAlgebraSectionsRingEquiv U x) s

/-- The morphism of function algebras `q_* 𝒪_W ⟶ p_* 𝒪_V` induced by `g : V ⟶ W` over `X` is an
isomorphism exactly when `g` induces isomorphisms `Γ(W, q⁻¹ U) ⟶ Γ(V, g⁻¹ q⁻¹ U)` for all opens `U`
of `X`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.isIso_pushforwardStructureAlgebraMap_iff (g : V ⟶ W)
    (h : g ≫ q = p) :
    IsIso (Scheme.Hom.pushforwardStructureAlgebraMap g h) ↔
      ∀ U : X.Opens, IsIso (g.app (q ⁻¹ᵁ U)) := by
  -- On sections over `U` the map is `g.app (q ⁻¹ᵁ U)`, up to the identifications of sections.
  have hU (U : X.Opens) :
      Function.Bijective (CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) U)
        ↔ IsIso (g.app (q ⁻¹ᵁ U)) := by
    have hp : p ⁻¹ᵁ U = g ⁻¹ᵁ q ⁻¹ᵁ U := by rw [← h, Scheme.Hom.comp_preimage]
    have hg : ⇑(CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) U) =
        (p.pushforwardStructureAlgebraSectionsRingEquiv U).symm ∘
          g.appLE (q ⁻¹ᵁ U) (p ⁻¹ᵁ U) hp.le ∘ q.pushforwardStructureAlgebraSectionsRingEquiv U :=
      funext (Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply g h U)
    rw [hg, EquivLike.comp_bijective, EquivLike.bijective_comp,
      ← ConcreteCategory.isIso_iff_bijective, Scheme.Hom.app_eq_appLE,
      g.appLE_congr hp.le rfl hp fun f ↦ IsIso f]
  -- `(CommMon.forget _).map` takes the underlying morphism of modules (`CommMon.forget_map`).
  have hX : IsIso (Scheme.Hom.pushforwardStructureAlgebraMap g h) ↔
      IsIso (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom :=
    (isIso_iff_of_reflects_iso _ (CommMon.forget X.Modules)).symm
  rw [hX, Scheme.Modules.Hom.isIso_iff_isIso_app]
  refine forall_congr' fun U ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective, ← funext (CommMon.sectionsAlgHom_apply _ U)]
  exact hU U

/-- On global sections, the morphism of function algebras induced by `g : V ⟶ W` over `X` is the
pullback `Γ(W, ⊤) ⟶ Γ(V, ⊤)` of global functions along `g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom
    (g : V ⟶ W) (h : g ≫ q = p) (x : Γ(q.pushforwardStructureAlgebra.X, ⊤)) :
    p.pushforwardStructureAlgebraΓRingEquiv.symm
        (CommMon.sectionsAlgHom (Scheme.Hom.pushforwardStructureAlgebraMap g h) ⊤ x) =
      g.appTop (q.pushforwardStructureAlgebraΓRingEquiv.symm x) := by
  subst h
  rw [Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_apply,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (by simp : (⊤ : W.Opens) ≤ q ⁻¹ᵁ ⊤)).op) _).symm

/-- The bijection `Scheme.Hom.freeHomPushforwardEquiv` is natural in the scheme over `X`:
composing a module map with pullback of regular functions along `g : V ⟶ W` pulls back its family
of global functions along `g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.freeHomPushforwardEquiv_comp (g : V ⟶ W)
    (h : g ≫ q = p) (I : Type u) (φ : SheafOfModules.free (R := X.ringCatSheaf) I ⟶
      (Scheme.Modules.pushforward q).obj (𝟙_ W.Modules)) :
    p.freeHomPushforwardEquiv I (φ ≫ (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom) =
      g.appTop ∘ q.freeHomPushforwardEquiv I φ :=
  -- By `SheafOfModules.freeHomEquiv_comp_apply`, the global section of `φ ≫ ψ` at a basis
  -- element is the image under `ψ` of that of `φ`.
  funext fun i ↦ (p.freeHomPushforwardEquiv_apply I _ i).trans <|
    ((congrArg (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv p).symm
      (CommMon.sectionsAlgHom_apply (Scheme.Hom.pushforwardStructureAlgebraMap g h) ⊤
        ((SheafOfModules.freeHomEquiv _ φ i).val (Opposite.op ⊤))).symm).trans
      (Scheme.Hom.pushforwardStructureAlgebraΓRingEquiv_symm_sectionsAlgHom g h _)).trans
    (congrArg g.appTop (q.freeHomPushforwardEquiv_apply I φ i).symm)

/-- The identity of a scheme over `X` induces the identity of its function algebra. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_id :
    Scheme.Hom.pushforwardStructureAlgebraMap (𝟙 V) (Category.id_comp p) = 𝟙 _ := by
  refine CommMon.hom_ext_of_sectionsAlgHom fun U ↦ AlgHom.ext fun x ↦ ?_
  have hid : Scheme.Hom.appLE (𝟙 V) (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) le_rfl = 𝟙 _ :=
    (Scheme.Hom.appLE_eq_app (𝟙 V)).trans (Scheme.Hom.id_app (p ⁻¹ᵁ U))
  simp only [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, hid,
    CommMon.sectionsAlgHom_id, AlgHom.id_apply, CommRingCat.id_apply, RingEquiv.symm_apply_apply]

/-- **Pulling back a linear functional transposes to pulling back regular functions.** For a
morphism `g : V ⟶ W` over `X` and a linear functional `φ : q^* M ⟶ 𝒪_W`, the transpose
`M ⟶ p_* 𝒪_V` of its pullback `p^* M ≅ g^* q^* M ⟶ g^* 𝒪_W ≅ 𝒪_V` along `g` is the transpose
`M ⟶ q_* 𝒪_W` of `φ` followed by pullback of regular functions along `g`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map
    (g : V ⟶ W) (h : g ≫ q = p) (M : X.Modules)
    (φ : (Scheme.Modules.pullback q).obj M ⟶ 𝟙_ W.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
        ((Scheme.Modules.pullbackCongr h).inv.app M ≫
          (Scheme.Modules.pullbackComp g q).inv.app M ≫ (Scheme.Modules.pullback g).map φ ≫
            (Scheme.Modules.pullbackObjUnitIso g).hom) =
      (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ φ ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- The composition isomorphism of pullback is conjugate to that of pushforward, and the
  -- transpose of `g^* 𝒪_W ≅ 𝒪_V` is the map `𝒪_W ⟶ g_* 𝒪_V` given by `g` on sections.
  rw [← Adjunction.homEquiv_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction q).comp
        (Scheme.Modules.pullbackPushforwardAdjunction g)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_homEquiv,
    Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  -- `rw` cannot rewrite `homEquiv_naturality_right` here, as in
  -- `Scheme.Modules.pullbackObjUnitIso_comp`: `SheafOfModules.unitToPushforwardObjUnit` is
  -- stated for the unfolded structure sheaf, so the step and the identification of
  -- `pushforwardCongr` for `g ≫ q = g ≫ q`, the identity on sections, are applied as terms.
  refine (congrArg (· ≫ (Scheme.Modules.pushforwardComp g q).hom.app _)
    ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv_naturality_right
      _ _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ _ ≫ ·)
        ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))))
  ext U x
  exact congrArg (fun f ↦ f.hom x) ((𝟙_ V.Modules).presheaf.map_id _).symm

variable {V' : Scheme.{u}} {p' : V' ⟶ X}

/-- Pullback of regular functions is contravariantly functorial in morphisms over `X`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraMap_comp (g : V' ⟶ V)
    (g' : V ⟶ W) (h : g ≫ p = p') (h' : g' ≫ q = p) :
    Scheme.Hom.pushforwardStructureAlgebraMap (g ≫ g') (by rw [Category.assoc, h', h]) =
      Scheme.Hom.pushforwardStructureAlgebraMap g' h' ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g h := by
  refine CommMon.hom_ext_of_sectionsAlgHom fun U ↦ AlgHom.ext fun x ↦ ?_
  simp only [CommMon.sectionsAlgHom_comp, AlgHom.comp_apply,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- Pullback of regular functions along `g : V ⟶ W` over `X` is linear over the global functions
of `W`: multiplying a function on `W` by `c` and then pulling back is pulling back and then
multiplying by `g^♯ c`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.globalSectionsSmul_pushforwardStructureAlgebraMap
    (g : V ⟶ W) (h : g ≫ q = p) (c : Γ(W, ⊤)) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom =
      (Scheme.Hom.pushforwardStructureAlgebraMap g h).hom.hom ≫
        (Scheme.Modules.pushforward p).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c)) := by
  -- `g^♯ : 𝒪_W ⟶ g_* 𝒪_V` is linear over `Γ(W, ⊤)`, where `c` acts on `g_* 𝒪_V` through
  -- `g^♯ c`; `u` types `g^♯` in `W.Modules`, whose unit `𝟙_` is `SheafOfModules.unit`, so that
  -- the composites below are formed there rather than in the category of sheaves of modules
  let u : 𝟙_ W.Modules ⟶ (Scheme.Modules.pushforward g).obj (𝟙_ V.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  have h₁ : (Scheme.Modules.pushforward q).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ≫
          (Scheme.Modules.pushforward q).map u =
      (Scheme.Modules.pushforward q).map u ≫
        (Scheme.Modules.pushforward q).map ((Scheme.Modules.pushforward g).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Scheme.Modules.pushforward_map_globalSectionsSmul,
      Scheme.Modules.globalSectionsSmul_naturality]
  -- then `q_* g_* ≅ (g ≫ q)_* = p_*` is natural
  have h₂ := (Scheme.Modules.pushforwardComp g q).hom.naturality
    (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))
  have h₃ := (Scheme.Modules.pushforwardCongr h).hom.naturality
    (Scheme.Modules.globalSectionsSmul (𝟙_ V.Modules) (g.appTop c))
  rw [Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  exact ((reassoc_of% h₁) _).trans (congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans
    (congrArg (_ ≫ ·) h₃)))

open MonObj in
variable (q) in
/-- The multiplication of the function algebra `q_* 𝒪_W` is bilinear over the global functions
of `W`: multiplying the two factors by `c` and `c'` and then multiplying them is multiplying them
and then multiplying by `c * c'`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_tensorHom_mul
    (c c' : Γ(W, ⊤)) :
    ((Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c) ⊗ₘ
        (Scheme.Modules.pushforward q).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c')) ≫
        μ[q.pushforwardStructureAlgebra.X] =
      μ[q.pushforwardStructureAlgebra.X] ≫ (Scheme.Modules.pushforward q).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c')) := by
  -- on `𝒪_W`, whose multiplication is the left unitor, multiplications by global functions
  -- commute with the unitors
  have h : (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c ⊗ₘ
      Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) c') ≫ (λ_ (𝟙_ W.Modules)).hom =
        (λ_ (𝟙_ W.Modules)).hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c') := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, unitors_equal,
      rightUnitor_naturality, Category.assoc, ← unitors_equal, mul_comm,
      Scheme.Modules.globalSectionsSmul_mul]
  have h' : (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul _ c ⊗ₘ
      Scheme.Modules.globalSectionsSmul _ c') ≫
        (Scheme.Modules.pushforward q).map (λ_ (𝟙_ W.Modules)).hom =
      (Scheme.Modules.pushforward q).map (λ_ (𝟙_ W.Modules)).hom ≫
        (Scheme.Modules.pushforward q).map
          (Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (c * c')) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  -- The function algebra is the image of the trivial algebra `𝒪_W` under the lax monoidal
  -- pushforward, so its multiplication is by definition the lax structure map followed by the
  -- pushforward of the left unitor; `rw` cannot unfold it, since its codomain is the carrier
  -- `q.pushforwardStructureAlgebra.X`, so the naturality of the lax structure map is applied as a
  -- term.
  exact (Functor.LaxMonoidal.μ_natural_assoc (Scheme.Modules.pushforward q) _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

variable (q) in
/-- Pushing forward along `q` the multiplication by a global function equal to `1` gives the
identity. Not a `simp` lemma: `simp` proves it from `globalSectionsSmul_one` and
`Functor.map_id`; it is stated for a function `c = 1` so that it applies to powers such as
`c ^ 0` without rewriting under the pushforward. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one
    (M : W.Modules) {c : Γ(W, ⊤)} (hc : c = 1) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul M c) = 𝟙 _ := by
  rw [hc, Scheme.Modules.globalSectionsSmul_one]
  exact (Scheme.Modules.pushforward q).map_id _

variable (q) in
/-- Pushing forward along `q` the multiplication by a global function equal to `0` gives the zero
morphism. Not a `simp` lemma, for the same reason as
`Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_one`. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforward_map_globalSectionsSmul_of_eq_zero
    (M : W.Modules) {c : Γ(W, ⊤)} (hc : c = 0) :
    (Scheme.Modules.pushforward q).map (Scheme.Modules.globalSectionsSmul M c) = 0 := by
  rw [hc, Scheme.Modules.globalSectionsSmul_zero, Functor.map_zero]

variable {Y T T' : Scheme.{u}}

/-- The comparison `f_* (q_* 𝒪_T) ≅ (q ≫ f)_* 𝒪_T` is natural in the scheme `T` over `Y`: it
intertwines the pushforward along `f` of pullback of regular functions along `g : T' ⟶ T` with
pullback of regular functions along `g` over `X`. -/
@[reassoc]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_naturality
    {q : T ⟶ Y} {q' : T' ⟶ Y} (f : Y ⟶ X) (g : T' ⟶ T) (hg : g ≫ q = q') :
    (Scheme.Modules.pushforward f).mapCommMon.map
          (Scheme.Hom.pushforwardStructureAlgebraMap g hg) ≫
        (q'.pushforwardStructureAlgebraCompIso f).hom =
      (q.pushforwardStructureAlgebraCompIso f).hom ≫
        Scheme.Hom.pushforwardStructureAlgebraMap g (by rw [← Category.assoc, hg]) := by
  subst hg
  apply CommMon.hom_ext
  apply Scheme.Modules.hom_ext
  intro U
  simp only [CommMon.comp_hom, Functor.mapCommMon_map_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom,
    Scheme.Hom.pushforwardStructureAlgebraMap_hom]
  -- On sections over `U`, `pushforwardComp` and `pushforwardCongr` are identities and both
  -- sides are `g.app` on `(g ≫ q ≫ f)⁻¹ U`; `simp` cannot split the composites because they
  -- mix the `X.Modules` and underlying sheaf category instances.
  rfl

end

end TauCeti

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- The function-algebra functor on all schemes over `X`: `q : T ⟶ X` goes to its algebra of
regular functions `q_* 𝒪_T`, and a morphism over `X` goes to pullback of regular functions along
it. -/
@[expose]
def overFunctions (X : Scheme.{u}) : (Over X)ᵒᵖ ⥤ CommMon X.Modules where
  obj T := T.unop.hom.pushforwardStructureAlgebra
  map g := Scheme.Hom.pushforwardStructureAlgebraMap g.unop.left (Over.w g.unop)
  map_id _ := Scheme.Hom.pushforwardStructureAlgebraMap_id
  map_comp g g' := Scheme.Hom.pushforwardStructureAlgebraMap_comp g'.unop.left g.unop.left
    (Over.w g'.unop) (Over.w g.unop)

/-- The function algebra of `q : T ⟶ X` is `q_* 𝒪_T`. -/
@[simp]
lemma overFunctions_obj {X : Scheme.{u}} (T : (Over X)ᵒᵖ) :
    (overFunctions X).obj T = T.unop.hom.pushforwardStructureAlgebra :=
  (rfl)

/-- A morphism over `X` acts on function algebras by pullback of regular functions. -/
@[simp]
lemma overFunctions_map {X : Scheme.{u}} {T T' : (Over X)ᵒᵖ} (g : T ⟶ T') :
    (overFunctions X).map g =
      Scheme.Hom.pushforwardStructureAlgebraMap g.unop.left (Over.w g.unop) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
