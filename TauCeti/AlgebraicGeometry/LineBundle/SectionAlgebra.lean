/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.SymmetricPower
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections

/-!
# The section algebra of an invertible sheaf

Let `f : X ⟶ S` be quasi-compact and quasi-separated and let `L` be an invertible sheaf on `X`.
The *section algebra* of `L` relative to `S` is the graded quasicoherent algebra

`⨁ₙ f_* Symⁿ L`

on `S` (`InvertibleSheaf.sectionAlgebra`): the pushforward
(`GradedQuasicoherentAlgebra.pushforward`) of the graded symmetric algebra `Sym L`
(`gradedSymmetricAlgebra`). Since `L` is invertible, `Symⁿ L` is its `n`-th tensor power, so the
homogeneous components are the direct images `f_* L^{⊗n}`, naturally in `L`
(`InvertibleSheaf.pushforwardTensorPowIsoSectionAlgebraObjX`), and over an affine `S` this is the
graded ring `⨁ₙ Γ(X, L^{⊗n})` of sections of the powers of `L`. When `L` is relatively ample, `X`
is an open subscheme of the relative `Proj` of this graded algebra (all of it under further
hypotheses, for instance when `f` is proper), and it is the graded algebra used in effective
descent of polarised schemes (SGA 1, Exposé VIII, §7). Its formation is functorial in `L`, so
isomorphic invertible sheaves have isomorphic section algebras.

Its formation commutes with flat base change (`InvertibleSheaf.sectionAlgebraBaseChangeIso`): for a
cartesian square `g' ≫ f = f' ≫ g` with `g` flat, the pullback along `g` of the section algebra of
`L` is the section algebra of `g'^* L`, as graded quasicoherent algebras. This is flat base change
of graded pushforwards (`GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`) followed by the
compatibility `g'^* Sym L ≅ Sym (g'^* L)` of symmetric algebras with pullback
(`InvertibleSheaf.pullbackGradedSymmetricAlgebraToQuasicoherentIso` of `LineBundle.SymmetricPower`,
from `pullbackGradedSymmetricAlgebraIso`). The comparison is natural in the invertible sheaf
(`InvertibleSheaf.sectionAlgebraBaseChangeNatIso`): it intertwines the algebra maps induced by
morphisms of polarisations (`InvertibleSheaf.sectionAlgebraBaseChangeIso_hom_naturality`).

Flat base change of section algebras is compatible with pasting cartesian squares
(`InvertibleSheaf.sectionAlgebraBaseChangeIso_paste_horiz_hom`), through the composition
comparisons of pullback. Consequently it is compatible with gluing data: for a morphism
`g^* A_L ⟶ A_M` given by base change along a cartesian square and `e : g'^* L ⟶ M`, and two further
cartesian squares over `k₁, k₂` with `k₁ ≫ g = k₂ ≫ g`, a gluing `ψ` of the two pullbacks of `M`
that corresponds under `e` to the canonical one induces, by base change, the canonical gluing of the
two pullbacks of `A_L` (`InvertibleSheaf.sectionAlgebraBaseChangeIso_gluing_comm`). This is the
form in which the section algebra of a polarisation descends together with its descent datum.
It also respects a commutative square of flat base changes with a compatible morphism of
polarisations (`InvertibleSheaf.sectionAlgebraBaseChangeIso_comm`), so that changing the base
before or after such an identification gives the same graded algebra map.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebra`: the section algebra
  `⨁ₙ f_* Symⁿ L`, as a functor of `L`, with homogeneous components `sectionAlgebra_obj_obj_X`
  and morphisms `sectionAlgebra_map_hom_hom_hom`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pushforwardTensorPowIsoSectionAlgebraObjX`: the
  degree-`n` component of the section algebra of `L` is `f_* L^{⊗n}`, naturally in `L`
  (`pushforwardTensorPowIsoSectionAlgebraObjX_hom_naturality`), and is the direct image of the
  multiplication `L^{⊗n} ⟶ Symⁿ L`
  (`pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra`);
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.of_mul_of_pushforwardTensorPowIsoSectionAlgebraObjX`:
  this identification is multiplicative, so the product of the elements attached to sections of
  `L^{⊗i}` and `L^{⊗j}` is the element attached to their product, and powers of the element
  attached to a section `t` are attached to the tensor powers of `t`
  (`of_pushforwardTensorPowIsoSectionAlgebraObjX_pow`);
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso`: its flat base change,
  described by `sectionAlgebraBaseChangeIso_hom`, naturally in the invertible sheaf
  (`sectionAlgebraBaseChangeNatIso`);
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso_paste_horiz_hom`: flat
  base change along a pasted square;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso_gluing_comm`: flat base
  change of section algebras carries compatible gluings of invertible sheaves to the canonical
  gluing of a pulled-back section algebra.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso_comm`: compatibility
  with a square of flat base changes and morphisms of polarisations.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.1 and §4.6.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Morphisms of Schemes*, Section *Relatively ample sheaves*, where a
  relatively ample invertible sheaf embeds its scheme into the relative `Proj` of its section
  algebra.
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable {X X' S S' : Scheme.{u}}

/-- The **section algebra** `⨁ₙ f_* Symⁿ L` of an invertible sheaf `L` on `X`, relative to a
quasi-compact quasi-separated `f : X ⟶ S`: the pushforward along `f` of the graded symmetric algebra
of `L`, as a graded quasicoherent algebra on `S`, functorially in `L`. Since `L` is invertible,
`Symⁿ L` is its `n`-th tensor power. -/
@[expose]
def sectionAlgebra (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    InvertibleSheaf X ⥤ GradedQuasicoherentAlgebra S :=
  toQuasicoherent X ⋙ gradedSymmetricAlgebra X ⋙ GradedQuasicoherentAlgebra.pushforward f

/-- The section algebra of `L` is the pushforward along `f` of the graded symmetric algebra of
`L`. -/
theorem sectionAlgebra_obj (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) :
    (sectionAlgebra f).obj L = (GradedQuasicoherentAlgebra.pushforward f).obj
      ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) :=
  rfl

/-- The section algebra acts on a morphism `φ` of invertible sheaves by the pushforward along `f`
of the morphism `Sym φ` of graded symmetric algebras. -/
theorem sectionAlgebra_map (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {L L' : InvertibleSheaf X} (φ : L ⟶ L') :
    (sectionAlgebra f).map φ = (GradedQuasicoherentAlgebra.pushforward f).map
      ((gradedSymmetricAlgebra X).map ((toQuasicoherent X).map φ)) :=
  rfl

/-- The degree-`n` component of the section algebra of `L` is the direct image `f_* Symⁿ L`. -/
@[simp]
theorem sectionAlgebra_obj_obj_X (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) (n : ℕ) :
    ((sectionAlgebra f).obj L).obj.X n =
      (Scheme.Modules.pushforward f).obj ((SheafOfModules.symmetricPower X.sheaf n).obj L.obj) :=
  (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n).trans
    (congrArg _ (gradedSymmetricAlgebra_obj_obj_X _ n))

/-- In degree `n`, the section algebra acts on a morphism `φ` of invertible sheaves by
`f_* Symⁿ φ`, up to the identifications `sectionAlgebra_obj_obj_X`. -/
@[simp]
theorem sectionAlgebra_map_hom_hom_hom (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {L L' : InvertibleSheaf X} (φ : L ⟶ L') (n : ℕ) :
    ((sectionAlgebra f).map φ).hom.hom.hom n =
      eqToHom (sectionAlgebra_obj_obj_X f L n) ≫
        (Scheme.Modules.pushforward f).map ((SheafOfModules.symmetricPower X.sheaf n).map φ.hom) ≫
          eqToHom (sectionAlgebra_obj_obj_X f L' n).symm := by
  rw [sectionAlgebra_map, GradedQuasicoherentAlgebra.pushforward_map_hom_hom_hom,
    gradedSymmetricAlgebra_map_hom_hom_hom]
  -- The composites mix the category structures of `X.Modules` and of `SheafOfModules`, so
  -- `Functor.map_comp`, `eqToHom_map` and `eqToHom_trans` only apply up to instances.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_trans]
  -- `(toQuasicoherent X).map φ` only forgets invertibility, so its underlying morphism is `φ.hom`.
  rfl

/-- The degree-`n` component of the section algebra `⨁ₙ f_* Symⁿ L` of an invertible sheaf `L` is
the direct image `f_* L^{⊗n}` of its `n`-th tensor power. -/
def pushforwardTensorPowIsoSectionAlgebraObjX (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) (n : ℕ) :
    (Scheme.Modules.pushforward f).obj (TauCeti.tensorPow L.obj n) ≅
      ((sectionAlgebra f).obj L).obj.X n :=
  (Scheme.Modules.pushforward f).mapIso
      ((SheafOfModules.isInvertible X).ι.mapIso (L.objTensorPowIsoSymmetricPower n)) ≪≫
    eqToIso (sectionAlgebra_obj_obj_X f L n).symm

/-- The identification of `f_* L^{⊗n}` with the degree-`n` component of the section algebra is
the direct image of the multiplication `L^{⊗n} ⟶ Symⁿ L`. -/
@[simp]
theorem pushforwardTensorPowIsoSectionAlgebraObjX_hom (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (L : InvertibleSheaf X) (n : ℕ) :
    (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom =
      (Scheme.Modules.pushforward f).map
          (SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) L.obj n) ≫
        eqToHom (sectionAlgebra_obj_obj_X f L n).symm := by
  dsimp only [pushforwardTensorPowIsoSectionAlgebraObjX, Iso.trans_hom, Functor.mapIso_hom,
    ObjectProperty.ι_map]
  rw [objTensorPowIsoSymmetricPower_hom_hom]
  -- `eqToIso.hom` only applies up to the category instances of `X.Modules` and `SheafOfModules`.
  rfl

/-- The identification of `f_* L^{⊗n}` with the degree-`n` component of the section algebra is
the direct image of the multiplication `L^{⊗n} ⟶ Symⁿ L` into the degree-`n` component of the
graded symmetric algebra (`tensorPowToGradedSymmetricAlgebra`), followed by the identification of
the degree-`n` component of a direct image. -/
theorem pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (L : InvertibleSheaf X) (n : ℕ) :
    (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom =
      (Scheme.Modules.pushforward f).map
          (tensorPowToGradedSymmetricAlgebra ((toQuasicoherent X).obj L) n) ≫
        eqToHom (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n).symm := by
  rw [pushforwardTensorPowIsoSectionAlgebraObjX_hom, tensorPowToGradedSymmetricAlgebra_def]
  -- the composite mixes the category structures of `X.Modules` and of `SheafOfModules`, so
  -- `Functor.map_comp` and `eqToHom_map` only apply up to instances
  erw [Functor.map_comp, eqToHom_map]
  rw [Category.assoc, eqToHom_trans]
  -- both sides are `f_* (L^{⊗ n} ⟶ Symⁿ L)` followed by a transport between the same modules,
  -- written in the category structures of `X.Modules` and of `SheafOfModules`
  rfl

/-- The identification of `f_* L^{⊗n}` with the degree-`n` component of the section algebra is
natural in `L`. -/
@[reassoc]
theorem pushforwardTensorPowIsoSectionAlgebraObjX_hom_naturality (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] {L L' : InvertibleSheaf X} (φ : L ⟶ L') (n : ℕ) :
    (Scheme.Modules.pushforward f).map (TauCeti.tensorPowMap φ.hom n) ≫
        (pushforwardTensorPowIsoSectionAlgebraObjX f L' n).hom =
      (pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom ≫
        ((sectionAlgebra f).map φ).hom.hom.hom n := by
  rw [sectionAlgebra_map_hom_hom_hom]
  dsimp only [pushforwardTensorPowIsoSectionAlgebraObjX, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, ObjectProperty.ι_map]
  rw [← Functor.map_comp_assoc, objTensorPowIsoSymmetricPower_hom_hom_naturality,
    symmetricPower_map_hom]
  -- The two changes of degree in the middle cancel. The goal mixes `Symⁿ L` as an object of
  -- `InvertibleSheaf X` and of `SheafOfModules`, which agree only after unfolding, so the
  -- cancellation is an `erw` whose side goal is the identification `sectionAlgebra_obj_obj_X`.
  erw [eqToIso.hom, Functor.map_comp_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  · -- The two sides now agree up to the proofs inside `eqToHom` and the category instances.
    rfl
  · exact (sectionAlgebra_obj_obj_X f L n).symm

/-! ### Multiplication of sections of powers -/

open MonoidalCategory in
/-- **The identification `f_* L^{⊗n} ≅ f_* Symⁿ L` is multiplicative.** It carries the tensor
comparison of pushforward followed by the block decomposition `L^{⊗i} ⊗ L^{⊗j} ≅ L^{⊗(j + i)}` to
the multiplication of the section algebra. -/
theorem pushforwardTensorPowIsoSectionAlgebraObjX_hom_tensorHom_comp_mul (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (L : InvertibleSheaf X) (i j : ℕ) :
    ((pushforwardTensorPowIsoSectionAlgebraObjX f L i).hom ⊗ₘ
        (pushforwardTensorPowIsoSectionAlgebraObjX f L j).hom) ≫
        ((sectionAlgebra f).obj L).obj.toMon.mul i j ≫
          eqToHom (congrArg ((sectionAlgebra f).obj L).obj.X (add_comm i j)) =
      Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) _ _ ≫
        (Scheme.Modules.pushforward f).map (TauCeti.tensorPowAddIso L.obj i j).hom ≫
          (pushforwardTensorPowIsoSectionAlgebraObjX f L (j + i)).hom := by
  rw [pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra,
    pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra,
    pushforwardTensorPowIsoSectionAlgebraObjX_hom_eq_map_tensorPowToGradedSymmetricAlgebra]
  exact GradedQuasicoherentAlgebra.pushforward_tensorHom_comp_mul f _ _ _ _ _
    (tensorPowAddIso_hom_comp_tensorPowToGradedSymmetricAlgebra ((toQuasicoherent X).obj L) i
      j).symm

/-- **The product of sections of powers.** Over an open `U` of `S`, the product in
`⨁ₙ Γ(U, f_* Symⁿ L)` of the elements attached to sections `u` of `L^{⊗i}` and `v` of `L^{⊗j}`
over `f⁻¹ U` is the element attached to their product `u ⊗ v`, a section of `L^{⊗(j + i)}`
(`AlgebraicGeometry.Scheme.Modules.mulTensorPowSections`). -/
theorem of_mul_of_pushforwardTensorPowIsoSectionAlgebraObjX (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (L : InvertibleSheaf X) (U : S.Opens) {i j : ℕ}
    (u : Γ(TauCeti.tensorPow L.obj i, f ⁻¹ᵁ U)) (v : Γ(TauCeti.tensorPow L.obj j, f ⁻¹ᵁ U)) :
    DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) i
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L i).hom.app U u) *
        DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) j
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L j).hom.app U v) =
      DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) (j + i)
        ((pushforwardTensorPowIsoSectionAlgebraObjX f L (j + i)).hom.app U
          (Scheme.Modules.mulTensorPowSections u v)) := by
  have h := congrArg (fun φ ↦ φ.app U (Scheme.Modules.tmulRight
      ((Scheme.Modules.pushforward f).obj (TauCeti.tensorPow L.obj i)) v u))
    (pushforwardTensorPowIsoSectionAlgebraObjX_hom_tensorHom_comp_mul f L i j)
  rw [DirectSum.of_mul_of, CommMon.sections_gMul_eq_mul_app_tmulRight]
  refine (Scheme.Modules.of_eqToHom_app (add_comm i j) _).symm.trans (congrArg _ ?_)
  refine (congrArg (Scheme.Modules.Hom.app
      (((sectionAlgebra f).obj L).obj.toMon.mul i j ≫ eqToHom (congrArg _ (add_comm i j))) U)
    (Scheme.Modules.tensorHom_app_tmulRight _
      (pushforwardTensorPowIsoSectionAlgebraObjX f L i).hom
      (pushforwardTensorPowIsoSectionAlgebraObjX f L j).hom (U := U) v u)).symm.trans (h.trans ?_)
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.mulTensorPowSections_def]
  exact congrArg _ (congrArg _ (Scheme.Modules.pushforward_μ_app_tmulRight f _ _ v u))

/-- **Powers of sections of powers.** Over an open `U` of `S`, the `k`-th power of the element of
`⨁ₙ Γ(U, f_* Symⁿ L)` attached to a section `t` of `L^{⊗n}` over `f⁻¹ U` is the element attached
to the image of the tensor power `t^{⊗k}` under `(L^{⊗n})^{⊗k} ≅ L^{⊗nk}`. -/
theorem of_pushforwardTensorPowIsoSectionAlgebraObjX_pow (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (L : InvertibleSheaf X) (U : S.Opens) {n : ℕ}
    (t : Γ(TauCeti.tensorPow L.obj n, f ⁻¹ᵁ U)) (k : ℕ) :
    DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) n
        ((pushforwardTensorPowIsoSectionAlgebraObjX f L n).hom.app U t) ^ k =
      DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) (n * k)
        ((pushforwardTensorPowIsoSectionAlgebraObjX f L (n * k)).hom.app U
          ((TauCeti.tensorPowMulIso L.obj n k).hom.app _
            (Scheme.Modules.tensorPowSection t k))) := by
  induction k with
  | zero =>
    -- `n * 0` is `0` by definition
    change _ = DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) 0
      ((pushforwardTensorPowIsoSectionAlgebraObjX f L 0).hom.app U
        ((TauCeti.tensorPowMulIso L.obj n 0).hom.app _ (Scheme.Modules.tensorPowSection t 0)))
    rw [pow_zero, Scheme.Modules.tensorPowSection_zero, TauCeti.tensorPowMulIso_zero]
    -- The element attached to `1` fixes the element attached to a preimage `v` of `1`, by the
    -- left unitor `𝒪 ⊗ L^{⊗ 0} ≅ L^{⊗ 0}`, so it is `1`.
    obtain ⟨v, hv⟩ : ∃ v : Γ(TauCeti.tensorPow L.obj 0, f ⁻¹ᵁ U),
        DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) 0
          ((pushforwardTensorPowIsoSectionAlgebraObjX f L 0).hom.app U v) = 1 :=
      ⟨_, (congrArg (DirectSum.of _ 0)
        ((pushforwardTensorPowIsoSectionAlgebraObjX f L 0).modules_inv_hom_id_app_apply U _)).trans
          (DirectSum.of_zero_one _)⟩
    refine hv.symm.trans (Eq.trans ?_ (mul_one _))
    rw [← hv, of_mul_of_pushforwardTensorPowIsoSectionAlgebraObjX,
      Scheme.Modules.mulTensorPowSections_def, TauCeti.tensorPowAddIso_zero]
    -- `L^{⊗ 0}` is `𝒪`, and the degree `0 + 0` is `0`, by definition
    exact congrArg (fun x ↦ DirectSum.of (fun k ↦ Γ(((sectionAlgebra f).obj L).obj.X k, U)) 0
      ((pushforwardTensorPowIsoSectionAlgebraObjX f L 0).hom.app U x))
        ((Scheme.Modules.leftUnitor_hom_app_tmulRight (1 : Γ(X, f ⁻¹ᵁ U)) v).trans
          (one_smul _ _)).symm
  | succ k ih =>
    rw [pow_succ', ih, of_mul_of_pushforwardTensorPowIsoSectionAlgebraObjX,
      Scheme.Modules.mulTensorPowSections_def, Scheme.Modules.tensorPowSection_succ,
      TauCeti.tensorPowMulIso_succ_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.whiskerLeft_app_tmulRight]
    -- `n * (k + 1)` is `n * k + n` by definition, so the final cast is the identity
    rfl

variable {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']

/-- **Flat base change of the section algebra.** For a cartesian square `g' ≫ f = f' ≫ g` with `g`
flat and `f`, `f'` quasi-compact and quasi-separated, the pullback along `g` of the section algebra
`⨁ₙ f_* Symⁿ L` is the section algebra `⨁ₙ f'_* Symⁿ (g'^* L)` of the pulled-back invertible sheaf,
as graded quasicoherent algebras. -/
def sectionAlgebraBaseChangeIso (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback g).obj ((sectionAlgebra f).obj L) ≅
      (sectionAlgebra f').obj ((pullback g').obj L) :=
  (GradedQuasicoherentAlgebra.pushforwardBaseChangeIso H).app _ ≪≫
    (GradedQuasicoherentAlgebra.pushforward f').mapIso
      (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L)

/-- The flat base change isomorphism of section algebras is the base change morphism of graded
pushforwards (`GradedQuasicoherentAlgebra.pushforwardBaseChange`), followed by the pushforward of
the comparison `g'^* Sym L ⟶ Sym (g'^* L)` of symmetric algebras with pullback. -/
@[simp]
theorem sectionAlgebraBaseChangeIso_hom (H : IsPullback g' f' f g) [Flat g]
    (L : InvertibleSheaf X) :
    (sectionAlgebraBaseChangeIso H L).hom =
      (GradedQuasicoherentAlgebra.pushforwardBaseChange H.toCommSq).app _ ≫
        (GradedQuasicoherentAlgebra.pushforward f').map
          (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom := by
  rw [← GradedQuasicoherentAlgebra.pushforwardBaseChangeIso_hom]
  -- The remaining steps unfold `Iso.trans`, `Iso.app` and `Functor.mapIso`.
  rfl

/-- Flat base change of section algebras is natural in the invertible sheaf, as an isomorphism
of functors to graded quasicoherent algebras. In particular it transports morphisms of
polarisations together with the multiplication on their section algebras. -/
def sectionAlgebraBaseChangeNatIso (H : IsPullback g' f' f g) [Flat g] :
    sectionAlgebra f ⋙ GradedQuasicoherentAlgebra.pullback g ≅
      pullback g' ⋙ sectionAlgebra f' :=
  Functor.isoWhiskerLeft (toQuasicoherent X ⋙ gradedSymmetricAlgebra X)
      (GradedQuasicoherentAlgebra.pushforwardBaseChangeIso H) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (toQuasicoherent X)
      (pullbackGradedSymmetricAlgebraNatIso g')) (GradedQuasicoherentAlgebra.pushforward f') ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (pullbackToQuasicoherentIso g').symm
      (gradedSymmetricAlgebra X')) (GradedQuasicoherentAlgebra.pushforward f')

/-- The natural flat base change comparison has the canonical objectwise section-algebra
comparison as its components. -/
@[simp]
theorem sectionAlgebraBaseChangeNatIso_hom_app (H : IsPullback g' f' f g) [Flat g]
    (L : InvertibleSheaf X) :
    (sectionAlgebraBaseChangeNatIso H).hom.app L = (sectionAlgebraBaseChangeIso H L).hom := by
  dsimp only [sectionAlgebra, sectionAlgebraBaseChangeNatIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_obj, Iso.symm_hom]
  rw [sectionAlgebraBaseChangeIso_hom, pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom,
    Functor.map_comp, GradedQuasicoherentAlgebra.pushforwardBaseChangeIso_hom,
    pullbackGradedSymmetricAlgebraNatIso_hom_app]

/-- The inverse components of the natural flat base change comparison are the inverses of the
canonical objectwise comparisons. -/
@[simp]
theorem sectionAlgebraBaseChangeNatIso_inv_app (H : IsPullback g' f' f g) [Flat g]
    (L : InvertibleSheaf X) :
    (sectionAlgebraBaseChangeNatIso H).inv.app L = (sectionAlgebraBaseChangeIso H L).inv := by
  exact (Iso.inv_eq_inv ((sectionAlgebraBaseChangeNatIso H).app L)
    (sectionAlgebraBaseChangeIso H L)).mpr (sectionAlgebraBaseChangeNatIso_hom_app H L)

/-- Flat base change of the section algebra intertwines the algebra maps induced by a morphism
of invertible sheaves. -/
@[reassoc]
theorem sectionAlgebraBaseChangeIso_hom_naturality (H : IsPullback g' f' f g) [Flat g]
    {L K : InvertibleSheaf X} (φ : L ⟶ K) :
    (GradedQuasicoherentAlgebra.pullback g).map ((sectionAlgebra f).map φ) ≫
        (sectionAlgebraBaseChangeIso H K).hom =
      (sectionAlgebraBaseChangeIso H L).hom ≫ (sectionAlgebra f').map ((pullback g').map φ) := by
  simpa only [Functor.comp_map, sectionAlgebraBaseChangeNatIso_hom_app] using
    (sectionAlgebraBaseChangeNatIso H).hom.naturality φ

/-- Flat base change of section algebras along two equal cartesian squares: transporting along
`b = b'` before the base change along `b'` is the base change along `b`, followed by the section
algebra of the transport along `t = t'`. -/
@[reassoc]
theorem eqToHom_app_comp_sectionAlgebraBaseChangeIso_hom {t t' : X' ⟶ X} {b b' : S' ⟶ S}
    (H : IsPullback t f' f b) (H' : IsPullback t' f' f b') (ht : t = t') (hb : b = b') [Flat b]
    [Flat b'] (L : InvertibleSheaf X) :
    (eqToHom (congrArg GradedQuasicoherentAlgebra.pullback hb)).app ((sectionAlgebra f).obj L) ≫
        (sectionAlgebraBaseChangeIso H' L).hom =
      (sectionAlgebraBaseChangeIso H L).hom ≫
        (sectionAlgebra f').map ((eqToHom (congrArg pullback ht)).app L) := by
  subst ht hb
  simp only [eqToHom_refl, NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

section Paste

variable {X'' S'' : Scheme.{u}} {f'' : X'' ⟶ S''} {k : S'' ⟶ S'} {g'' : X'' ⟶ X'}
  [QuasiCompact f''] [QuasiSeparated f'']

/-- **Flat base change of section algebras along a pasted square.** For cartesian squares
`g' ≫ f = f' ≫ g` and `g'' ≫ f' = f'' ≫ k` with `g` and `k` flat, the base change along the
pasted square is, through the composition comparisons of pullback, the pullback along `k` of the
base change along the first square followed by the base change along the second. -/
theorem sectionAlgebraBaseChangeIso_paste_horiz_hom (H₁ : IsPullback g' f' f g)
    (H₂ : IsPullback g'' f'' f' k) [Flat g] [Flat k] (L : InvertibleSheaf X) :
    (sectionAlgebraBaseChangeIso (H₂.paste_horiz H₁) L).hom =
      (GradedQuasicoherentAlgebra.pullbackComp k g).inv.app _ ≫
        (GradedQuasicoherentAlgebra.pullback k).map (sectionAlgebraBaseChangeIso H₁ L).hom ≫
          (sectionAlgebraBaseChangeIso H₂ ((pullback g').obj L)).hom ≫
            (sectionAlgebra f'').map ((pullbackComp g'' g').hom.app L) := by
  -- Identify the two proofs of the pasted square before evaluating at an object: under
  -- `NatTrans.app` the kernel would unfold the base change morphism instead.
  rw [sectionAlgebraBaseChangeIso_hom, sectionAlgebraBaseChangeIso_hom,
    sectionAlgebraBaseChangeIso_hom,
    show GradedQuasicoherentAlgebra.pushforwardBaseChange (H₂.paste_horiz H₁).toCommSq =
      GradedQuasicoherentAlgebra.pushforwardBaseChange (H₂.toCommSq.horiz_comp H₁.toCommSq)
      from rfl,
    GradedQuasicoherentAlgebra.pushforwardBaseChange_horiz_comp H₁.toCommSq H₂.toCommSq]
  simp only [sectionAlgebra_obj, sectionAlgebra_map, CategoryTheory.Functor.map_comp,
    Category.assoc]
  have nat := (GradedQuasicoherentAlgebra.pushforwardBaseChange H₂.toCommSq).naturality
    (pullbackGradedSymmetricAlgebraToQuasicoherentIso g' L).hom
  dsimp only [Functor.comp_map] at nat
  rw [reassoc_of% nat, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp,
    pullbackComp_hom_app_comp_pullbackGradedSymmetricAlgebraToQuasicoherentIso_hom]

/-- `sectionAlgebraBaseChangeIso_paste_horiz_hom`, read from the two successive base changes:
the pullback along `k` of the base change along the first square, followed by the base change
along the second, is the base change along the pasted square up to the composition comparisons. -/
@[reassoc]
theorem pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraBaseChangeIso_hom
    (H₁ : IsPullback g' f' f g) (H₂ : IsPullback g'' f'' f' k) [Flat g] [Flat k]
    (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback k).map (sectionAlgebraBaseChangeIso H₁ L).hom ≫
        (sectionAlgebraBaseChangeIso H₂ ((pullback g').obj L)).hom =
      (GradedQuasicoherentAlgebra.pullbackComp k g).hom.app _ ≫
        (sectionAlgebraBaseChangeIso (H₂.paste_horiz H₁) L).hom ≫
          (sectionAlgebra f'').map ((pullbackComp g'' g').inv.app L) := by
  rw [sectionAlgebraBaseChangeIso_paste_horiz_hom H₁ H₂]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    Iso.hom_inv_id_app_assoc]
  dsimp only [Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]

section BaseChangeSquare

variable {Y Y' T T' : Scheme.{u}} {h : Y ⟶ T} {h' : Y' ⟶ T'}
  {a : Y' ⟶ X'} {b : Y ⟶ X} {s : T' ⟶ S'} {t : T ⟶ S} {r : T' ⟶ T} {q : Y' ⟶ Y}
  [QuasiCompact h] [QuasiSeparated h] [QuasiCompact h'] [QuasiSeparated h']

/-- Flat base change of section algebras commutes with a square of base changes, including a
compatible morphism of polarisations. The four cartesian squares form a cube, with commutative
faces `a ≫ g' = q ≫ b` on total spaces and `s ≫ g = r ≫ t` on bases. The compatibility hypothesis
identifies the two induced morphisms of line bundles on `Y'`. The conclusion identifies
the induced morphisms of graded algebras, hence includes every homogeneous multiplication. -/
theorem sectionAlgebraBaseChangeIso_comm
    (H : IsPullback g' f' f g) (Ha : IsPullback a h' f' s)
    (Hb : IsPullback b h f t) (Hq : IsPullback q h' h r)
    (w : a ≫ g' = q ≫ b) (v : s ≫ g = r ≫ t)
    [Flat g] [Flat s] [Flat t] [Flat r]
    {L : InvertibleSheaf X} {M : InvertibleSheaf X'} {N : InvertibleSheaf Y'}
    (e : (pullback g').obj L ⟶ M)
    (ψ : (pullback a).obj M ⟶ N)
    (e' : (pullback q).obj ((pullback b).obj L) ⟶ N)
    (he : (pullbackComp a g').inv.app L ≫ (pullback a).map e ≫ ψ =
      (eqToHom (congrArg pullback w)).app L ≫ (pullbackComp q b).inv.app L ≫ e') :
    (GradedQuasicoherentAlgebra.pullback s).map
          ((sectionAlgebraBaseChangeIso H L).hom ≫ (sectionAlgebra f').map e) ≫
        (sectionAlgebraBaseChangeIso Ha M).hom ≫ (sectionAlgebra h').map ψ =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq (CommSq.mk v)).hom.app
          ((sectionAlgebra f).obj L) ≫
        (GradedQuasicoherentAlgebra.pullback r).map (sectionAlgebraBaseChangeIso Hb L).hom ≫
          (sectionAlgebraBaseChangeIso Hq ((pullback b).obj L)).hom ≫
            (sectionAlgebra h').map e' := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    sectionAlgebraBaseChangeIso_hom_naturality_assoc,
    pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraBaseChangeIso_hom_assoc,
    pullback_map_sectionAlgebraBaseChangeIso_hom_comp_sectionAlgebraBaseChangeIso_hom_assoc,
    GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [eqToHom_app_comp_sectionAlgebraBaseChangeIso_hom_assoc (Ha.paste_horiz H)
    (Hq.paste_horiz Hb) w v]
  simp only [← CategoryTheory.Functor.map_comp]
  rw [he]

end BaseChangeSquare

/-- **Flat base change of section algebras is compatible with gluing data.** Let
`g' ≫ f = f' ≫ g` be a cartesian square with `g` flat, and let `e : g'^* L ⟶ M`, so that
`Ψ : g^* A_L ⟶ A_M` is flat base change followed by the section algebra of `e` (an isomorphism
when `e` is one). Let `a, c : X'' ⟶ X'` sit in cartesian squares over flat `k₁, k₂ : S'' ⟶ S'`
with `k₁ ≫ g = k₂ ≫ g` and `a ≫ g' = c ≫ g'`, and let `ψ : a^* M ⟶ c^* M` correspond under `e`
to the canonical identification `a^* g'^* L ≅ (a ≫ g')^* L = (c ≫ g')^* L ≅ c^* g'^* L`. Then
`Ψ` intertwines the canonical identification `k₁^* g^* A_L ≅ k₂^* g^* A_L` with the morphism
`k₁^* A_M ⟶ k₂^* A_M` induced by `ψ` through flat base change. -/
theorem sectionAlgebraBaseChangeIso_gluing_comm {a c : X'' ⟶ X'}
    {k₁ k₂ : S'' ⟶ S'} (H : IsPullback g' f' f g) (Ha : IsPullback a f'' f' k₁)
    (Hb : IsPullback c f'' f' k₂) (sq : CommSq k₁ k₂ g g) [Flat g] [Flat k₁] [Flat k₂]
    {L : InvertibleSheaf X} {M : InvertibleSheaf X'} (e : (pullback g').obj L ⟶ M)
    (ψ : (pullback a).obj M ⟶ (pullback c).obj M) (hac : a ≫ g' = c ≫ g')
    (hψ : (pullbackComp a g').inv.app L ≫ (pullback a).map e ≫ ψ =
      (eqToHom (congrArg pullback hac)).app L ≫ (pullbackComp c g').inv.app L ≫
        (pullback c).map e) :
    (GradedQuasicoherentAlgebra.pullback k₁).map
          ((sectionAlgebraBaseChangeIso H L).hom ≫ (sectionAlgebra f').map e) ≫
        (sectionAlgebraBaseChangeIso Ha M).hom ≫ (sectionAlgebra f'').map ψ =
      (GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq sq).hom.app _ ≫
        (GradedQuasicoherentAlgebra.pullback k₂).map
            ((sectionAlgebraBaseChangeIso H L).hom ≫ (sectionAlgebra f').map e) ≫
          (sectionAlgebraBaseChangeIso Hb M).hom := by
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc,
    sectionAlgebraBaseChangeIso_hom_naturality] using
    sectionAlgebraBaseChangeIso_comm H Ha H Hb hac sq.w e ψ ((pullback c).map e) hψ

end Paste

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
