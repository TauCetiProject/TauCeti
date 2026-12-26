/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Cartesian.Local.Product
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Isofibration
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Finite products in the category of loose arrows

Binary products of loose arrows over products of objects give categorical products in
`LooseArrow D`. Conversely, a limiting binary fan with the prescribed frames gives the
cell-level pairing, including for noncanonical representatives of the paired tight arrows.
The nullary counterpart is a local terminal over terminal endpoints.

The resulting finite products are preserved by both endpoint functors.
`hasFiniteProducts_and_preservesFiniteProducts_src_tgt_iff` proves the converse when the
source–target functor is an isofibration, in particular in any equipment. We lift the two
product comparison isomorphisms together to put the product over the chosen endpoints.
This connects the cell formulation of precartesian structure to ordinary limit preservation,
as in E. Aleiferi,
*Cartesian double categories with an emphasis on characterizing spans*
([arXiv:1809.06940](https://arxiv.org/abs/1809.06940), Proposition 4.1.2).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace LooseProduct

variable {a b a' b' : D} [HasBinaryProduct a a'] [HasBinaryProduct b b']
  {m : Loose a b} {n : Loose a' b'}

private theorem frames_eq {X : LooseArrow D} {p : Loose (a ⨯ a') (b ⨯ b')}
    {π : Cell p m prod.fst prod.fst} {ρ : Cell p n prod.snd prod.snd}
    {φ : X ⟶ (⟨_, _, p⟩ : LooseArrow D)} {α : X ⟶ (⟨_, _, m⟩ : LooseArrow D)}
    {β : X ⟶ (⟨_, _, n⟩ : LooseArrow D)}
    (h₁ : φ ≫ ⟨_, _, π⟩ = α) (h₂ : φ ≫ ⟨_, _, ρ⟩ = β)
    {h : X.src ⟶ a ⨯ a'} {k : X.tgt ⟶ b ⨯ b'}
    (hf : h ≫ prod.fst = α.left) (hg : k ≫ prod.fst = α.right)
    (hf' : h ≫ prod.snd = β.left) (hg' : k ≫ prod.snd = β.right) :
    φ.left = h ∧ φ.right = k :=
  ⟨prod.hom_ext ((congrArg LooseArrow.Hom.left h₁).trans hf.symm)
    ((congrArg LooseArrow.Hom.left h₂).trans hf'.symm),
   prod.hom_ext ((congrArg LooseArrow.Hom.right h₁).trans hg.symm)
    ((congrArg LooseArrow.Hom.right h₂).trans hg'.symm)⟩

/-- The projection cells of a loose product exhibit a product in the category of loose arrows. -/
noncomputable def isLimit (P : LooseProduct m n) :
    IsLimit (BinaryFan.mk (X := (⟨a, b, m⟩ : LooseArrow D)) (Y := ⟨a', b', n⟩)
      (P := ⟨_, _, P.loose⟩) ⟨_, _, P.fst⟩ ⟨_, _, P.snd⟩) := by
  refine BinaryFan.IsLimit.mk _
    (fun α β => ⟨prod.lift α.left β.left, prod.lift α.right β.right,
      P.lift α.cell β.cell (prod.lift_fst _ _) (prod.lift_fst _ _)
        (prod.lift_snd _ _) (prod.lift_snd _ _)⟩) ?_ ?_ ?_
  · intro X α β
    exact (LooseArrow.mk_comp_mk_eq_mk_iff (prod.lift_fst _ _) (prod.lift_fst _ _)).2
      (P.lift_fst ..)
  · intro X α β
    exact (LooseArrow.mk_comp_mk_eq_mk_iff (prod.lift_snd _ _) (prod.lift_snd _ _)).2
      (P.lift_snd ..)
  · rintro X α β ⟨h, k, φ⟩ h₁ h₂
    obtain ⟨hl, hr⟩ := frames_eq (π := P.fst) (ρ := P.snd) h₁ h₂
      (prod.lift_fst _ _) (prod.lift_fst _ _) (prod.lift_snd _ _) (prod.lift_snd _ _)
    dsimp at hl hr
    subst h k
    exact LooseArrow.Hom.ext' rfl rfl (heq_of_eq (P.lift_unique _ _ _ _ _ _ φ
      ((LooseArrow.mk_comp_mk_eq_mk_iff _ _).1 h₁)
      ((LooseArrow.mk_comp_mk_eq_mk_iff _ _).1 h₂)))

/-- Categorical pairing pairs both frames and the underlying cells. -/
@[simp]
theorem isLimit_lift (P : LooseProduct m n) {X : LooseArrow D}
    (α : X ⟶ (⟨a, b, m⟩ : LooseArrow D)) (β : X ⟶ (⟨a', b', n⟩ : LooseArrow D)) :
    BinaryFan.IsLimit.lift P.isLimit α β =
      ⟨prod.lift α.left β.left, prod.lift α.right β.right,
        P.lift α.cell β.cell (prod.lift_fst _ _) (prod.lift_fst _ _)
          (prod.lift_snd _ _) (prod.lift_snd _ _)⟩ := (rfl)

/-- Source preserves the product exhibited by a loose product. -/
theorem preservesLimit_src (P : LooseProduct m n) :
    PreservesLimit (pair (⟨a, b, m⟩ : LooseArrow D) ⟨a', b', n⟩) (src D) :=
  preservesLimit_of_preserves_limit_cone P.isLimit
    ((isLimitMapConeBinaryFanEquiv (src D) _ _).symm (prodIsProd a a'))

/-- Target preserves the product exhibited by a loose product. -/
theorem preservesLimit_tgt (P : LooseProduct m n) :
    PreservesLimit (pair (⟨a, b, m⟩ : LooseArrow D) ⟨a', b', n⟩) (tgt D) :=
  preservesLimit_of_preserves_limit_cone P.isLimit
    ((isLimitMapConeBinaryFanEquiv (tgt D) _ _).symm (prodIsProd b b'))

variable {p : Loose (a ⨯ a') (b ⨯ b')} (π : Cell p m prod.fst prod.fst)
  (ρ : Cell p n prod.snd prod.snd)
  (H : IsLimit (BinaryFan.mk (X := (⟨a, b, m⟩ : LooseArrow D)) (Y := ⟨a', b', n⟩)
    (P := ⟨_, _, p⟩) ⟨_, _, π⟩ ⟨_, _, ρ⟩))

private noncomputable def liftOver {c d : D} {q : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell q m f g) (β : Cell q n f' g')
    (hf : h ≫ prod.fst = f) (hg : k ≫ prod.fst = g)
    (hf' : h ≫ prod.snd = f') (hg' : k ≫ prod.snd = g') :
    { φ : Cell q p h k //
      (⟨h, k, φ⟩ : (⟨c, d, q⟩ : LooseArrow D) ⟶ ⟨_, _, p⟩) =
        BinaryFan.IsLimit.lift H ⟨_, _, α⟩ ⟨_, _, β⟩ } := by
  have h₁ := BinaryFan.IsLimit.lift_fst (W := (⟨c, d, q⟩ : LooseArrow D)) H
    ⟨_, _, α⟩ ⟨_, _, β⟩
  have h₂ := BinaryFan.IsLimit.lift_snd (W := (⟨c, d, q⟩ : LooseArrow D)) H
    ⟨_, _, α⟩ ⟨_, _, β⟩
  generalize BinaryFan.IsLimit.lift H _ _ = L at h₁ h₂ ⊢
  rcases L with ⟨l, r, φ⟩
  obtain ⟨hl, hr⟩ := frames_eq (π := π) (ρ := ρ) h₁ h₂ hf hg hf' hg'
  dsimp at hl hr
  subst l r
  exact ⟨φ, rfl⟩

/-- Recover the cell-level product from a limiting fan over the chosen endpoint products. -/
noncomputable def ofIsLimit : LooseProduct m n where
  loose := p
  fst := π
  snd := ρ
  lift α β hf hg hf' hg' := (liftOver π ρ H α β hf hg hf' hg').val
  lift_fst α β hf hg hf' hg' := by
    apply (LooseArrow.mk_comp_mk_eq_mk_iff (X := ⟨_, _, _⟩) (Y := ⟨_, _, p⟩)
      (Z := ⟨_, _, m⟩) hf hg).1
    rw [(liftOver π ρ H α β hf hg hf' hg').property]
    exact BinaryFan.IsLimit.lift_fst H _ _
  lift_snd α β hf hg hf' hg' := by
    apply (LooseArrow.mk_comp_mk_eq_mk_iff (X := ⟨_, _, _⟩) (Y := ⟨_, _, p⟩)
      (Z := ⟨_, _, n⟩) hf' hg').1
    rw [(liftOver π ρ H α β hf hg hf' hg').property]
    exact BinaryFan.IsLimit.lift_snd H _ _
  lift_unique := by
    intro c d q h k f g f' g' α β hf hg hf' hg' ψ e₁ e₂
    have e : (⟨h, k, ψ⟩ : (⟨c, d, q⟩ : LooseArrow D) ⟶ ⟨_, _, p⟩) =
        BinaryFan.IsLimit.lift H ⟨_, _, α⟩ ⟨_, _, β⟩ :=
      BinaryFan.IsLimit.hom_ext H
        (((LooseArrow.mk_comp_mk_eq_mk_iff hf hg).2 e₁).trans
          (BinaryFan.IsLimit.lift_fst H _ _).symm)
        (((LooseArrow.mk_comp_mk_eq_mk_iff hf' hg').2 e₂).trans
          (BinaryFan.IsLimit.lift_snd H _ _).symm)
    exact eq_of_heq (congr_arg_heq LooseArrow.Hom.cell
      (e.trans (liftOver π ρ H α β hf hg hf' hg').property.symm))

@[simp]
theorem ofIsLimit_loose : (ofIsLimit π ρ H).loose = p := (rfl)

/-- Bundling the recovered pairing with its supplied frames gives the categorical lift
after identifying the recovered loose arrow with the original vertex. -/
theorem ofIsLimit_lift {c d : D} {q : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell q m f g) (β : Cell q n f' g')
    (hf : h ≫ prod.fst = f) (hg : k ≫ prod.fst = g)
    (hf' : h ≫ prod.snd = f') (hg' : k ≫ prod.snd = g') :
    (⟨h, k, cast (congrArg (fun r => Cell q r h k) (ofIsLimit_loose π ρ H))
      ((ofIsLimit π ρ H).lift α β hf hg hf' hg')⟩ :
        (⟨c, d, q⟩ : LooseArrow D) ⟶ ⟨_, _, p⟩) =
      BinaryFan.IsLimit.lift H ⟨_, _, α⟩ ⟨_, _, β⟩ :=
  (liftOver π ρ H α β hf hg hf' hg').property

/-- The recovered pairing has the cell of the categorical lift, with the supplied frames. -/
theorem ofIsLimit_lift_heq {c d : D} {q : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell q m f g) (β : Cell q n f' g')
    (hf : h ≫ prod.fst = f) (hg : k ≫ prod.fst = g)
    (hf' : h ≫ prod.snd = f') (hg' : k ≫ prod.snd = g') :
    (ofIsLimit π ρ H).lift α β hf hg hf' hg' ≍
      (BinaryFan.IsLimit.lift (W := (⟨c, d, q⟩ : LooseArrow D)) H ⟨_, _, α⟩ ⟨_, _, β⟩).cell :=
  (cast_heq (congrArg (fun r => Cell q r h k) (ofIsLimit_loose π ρ H)) _).symm.trans
    (congr_arg_heq LooseArrow.Hom.cell
      (ofIsLimit_lift π ρ H α β hf hg hf' hg'))

theorem ofIsLimit_fst_heq : (ofIsLimit π ρ H).fst ≍ π := (HEq.rfl)

theorem ofIsLimit_snd_heq : (ofIsLimit π ρ H).snd ≍ ρ := (HEq.rfl)

@[simp]
theorem ofIsLimit_isLimit (P : LooseProduct m n) : ofIsLimit P.fst P.snd P.isLimit = P :=
  LooseProduct.ext (ofIsLimit_loose ..) (ofIsLimit_fst_heq ..) (ofIsLimit_snd_heq ..)

end LooseProduct

namespace LocalTerminal

variable {a b : D} (T : LocalTerminal a b) (ha : IsTerminal a) (hb : IsTerminal b)

/-- A local terminal with terminal endpoints is terminal among all loose arrows. -/
def isTerminalLooseArrow : IsTerminal (⟨a, b, T.loose⟩ : LooseArrow D) :=
  IsTerminal.ofUniqueHom
    (fun X => ⟨ha.from X.src, hb.from X.tgt, T.lift X.loose _ _⟩)
    (fun _ _ => LooseArrow.hom_ext (ha.hom_ext _ _) (hb.hom_ext _ _) (T.lift_unique _))

@[simp]
theorem isTerminalLooseArrow_from (X : LooseArrow D) :
    (T.isTerminalLooseArrow ha hb).from X =
      ⟨ha.from X.src, hb.from X.tgt, T.lift X.loose _ _⟩ := (rfl)

/-- A terminal loose arrow over terminal endpoints admits a unique cell with any given frames. -/
def _root_.CategoryTheory.Limits.IsTerminal.localTerminalOfLooseArrow {p : Loose a b}
    (H : IsTerminal (⟨a, b, p⟩ : LooseArrow D)) : LocalTerminal a b where
  loose := p
  lift q f g := (H.from ⟨_, _, q⟩).cell.cast (ha.hom_ext _ f) (hb.hom_ext _ g)
  lift_unique := by
    intro c d q f g φ
    have e := H.hom_ext (Y := (⟨c, d, q⟩ : LooseArrow D)) (H.from _) ⟨f, g, φ⟩
    exact (LooseArrow.cell_cast_eq_of_eq e).symm

/-- The local lift is the cell of the terminal morphism with its frames transported. -/
theorem _root_.CategoryTheory.Limits.IsTerminal.localTerminalOfLooseArrow_lift_heq
    {p : Loose a b}
    (H : IsTerminal (⟨a, b, p⟩ : LooseArrow D)) {c d : D} (q : Loose c d)
    (f : c ⟶ a) (g : d ⟶ b) :
    (ha.localTerminalOfLooseArrow hb H).lift q f g ≍ (H.from ⟨c, d, q⟩).cell :=
  Cell.cast_heq _ (ha.hom_ext _ f) (hb.hom_ext _ g)

@[simp]
theorem _root_.CategoryTheory.Limits.IsTerminal.localTerminalOfLooseArrow_loose
    {p : Loose a b}
    (H : IsTerminal (⟨a, b, p⟩ : LooseArrow D)) :
    (ha.localTerminalOfLooseArrow hb H).loose = p := (rfl)

@[simp]
theorem localTerminalOfLooseArrow_isTerminalLooseArrow :
    ha.localTerminalOfLooseArrow hb (T.isTerminalLooseArrow ha hb) = T :=
  LocalTerminal.ext (ha.localTerminalOfLooseArrow_loose hb _)

end LocalTerminal

namespace LooseArrow

variable [HasBinaryProducts D]
  (hP : ∀ {a b a' b' : D} (m : Loose a b) (n : Loose a' b'), Nonempty (LooseProduct m n))

include hP in
/-- Products over binary products of objects give all binary products of loose arrows. -/
theorem hasBinaryProducts : HasBinaryProducts (LooseArrow D) := by
  have : ∀ {X Y : LooseArrow D}, HasLimit (pair X Y) :=
    fun {X Y} => ⟨_, (hP X.loose Y.loose).some.isLimit⟩
  exact hasBinaryProducts_of_hasLimit_pair _

variable [HasTerminal D] (hT : Nonempty (LocalTerminal (⊤_ D) (⊤_ D)))

include hP hT

/-- Finite products of loose arrows over finite products of objects give finite products in
the category of loose arrows. -/
theorem hasFiniteProducts : HasFiniteProducts (LooseArrow D) := by
  have := hasBinaryProducts hP
  have := (hT.some.isTerminalLooseArrow terminalIsTerminal terminalIsTerminal).hasTerminal
  exact hasFiniteProducts_of_has_binary_and_terminal

private theorem preservesFiniteProducts_endpoint (F : LooseArrow D ⥤ D)
    (hpair : ∀ {X Y : LooseArrow D}, LooseProduct X.loose Y.loose → PreservesLimit (pair X Y) F)
    (hterminal : IsTerminal (F.obj ⟨_, _, hT.some.loose⟩)) : PreservesFiniteProducts F := by
  have := hasFiniteProducts hP hT
  have : PreservesLimitsOfShape (Discrete WalkingPair) F := by
    constructor
    intro K
    have := hpair (X := K.obj ⟨WalkingPair.left⟩) (Y := K.obj ⟨WalkingPair.right⟩)
      (hP _ _).some
    exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm
  have : PreservesLimit (Functor.empty.{0} (LooseArrow D)) F :=
    preservesLimit_of_preserves_limit_cone
      (hT.some.isTerminalLooseArrow terminalIsTerminal terminalIsTerminal)
      ((isLimitMapConeEmptyConeEquiv F _).symm hterminal)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  exact .of_preserves_binary_and_terminal _

/-- Source preserves finite products when all binary loose products exist and there is a
local terminal over the terminal object of the tight category. -/
theorem preservesFiniteProducts_src : PreservesFiniteProducts (PseudoDoubleCategory.src D) :=
  preservesFiniteProducts_endpoint hP hT _ (fun P => P.preservesLimit_src) terminalIsTerminal

/-- Target preserves finite products when all binary loose products exist and there is a
local terminal over the terminal object of the tight category. -/
theorem preservesFiniteProducts_tgt : PreservesFiniteProducts (PseudoDoubleCategory.tgt D) :=
  preservesFiniteProducts_endpoint hP hT _ (fun P => P.preservesLimit_tgt) terminalIsTerminal

end LooseArrow

section Isofibration

variable [(srcTgt D).IsIsofibration]

namespace LooseProduct

variable {X Y : LooseArrow D} [HasBinaryProduct X.src Y.src] [HasBinaryProduct X.tgt Y.tgt]

omit [(srcTgt D).IsIsofibration] in
private theorem nonempty_of_fan {p : Loose (X.src ⨯ Y.src) (X.tgt ⨯ Y.tgt)}
    (π : (⟨_, _, p⟩ : LooseArrow D) ⟶ X) (ρ : (⟨_, _, p⟩ : LooseArrow D) ⟶ Y)
    (H : IsLimit (BinaryFan.mk π ρ)) (hl : π.left = prod.fst) (hr : π.right = prod.fst)
    (kl : ρ.left = prod.snd) (kr : ρ.right = prod.snd) :
    Nonempty (LooseProduct X.loose Y.loose) := by
  rcases X with ⟨a, b, m⟩
  rcases Y with ⟨a', b', n⟩
  rcases π with ⟨f, g, α⟩
  rcases ρ with ⟨h, k, β⟩
  dsimp at hl hr kl kr
  subst f g h k
  exact ⟨ofIsLimit α β H⟩

/-- When the source–target functor is an isofibration, a binary product of loose arrows
preserved by both endpoint functors yields a loose product over the chosen tight products
`X.src ⨯ Y.src` and `X.tgt ⨯ Y.tgt`. -/
theorem nonempty_of_preservesLimit [HasBinaryProduct X Y]
    [PreservesLimit (pair X Y) (src D)] [PreservesLimit (pair X Y) (tgt D)] :
    Nonempty (LooseProduct X.loose Y.loose) := by
  obtain ⟨p, e, hl, hr⟩ := (X ⨯ Y).exists_iso_of_isIsofibration
    (a := X.src ⨯ Y.src) (b := X.tgt ⨯ Y.tgt)
    (PreservesLimitPair.iso (src D) X Y).symm (PreservesLimitPair.iso (tgt D) X Y).symm
  refine nonempty_of_fan (p := p) (e.hom ≫ prod.fst) (e.hom ≫ prod.snd)
    (IsLimit.ofIsoLimit (prodIsProd X Y) (BinaryFan.ext e rfl rfl).symm) ?_ ?_ ?_ ?_
  · rw [LooseArrow.comp_left, hl]
    exact PreservesLimitPair.iso_inv_fst (src D) X Y
  · rw [LooseArrow.comp_right, hr]
    exact PreservesLimitPair.iso_inv_fst (tgt D) X Y
  · rw [LooseArrow.comp_left, hl]
    exact PreservesLimitPair.iso_inv_snd (src D) X Y
  · rw [LooseArrow.comp_right, hr]
    exact PreservesLimitPair.iso_inv_snd (tgt D) X Y

end LooseProduct

/-- A terminal loose arrow whose endpoints are terminal can be placed over any two terminal
objects when the source–target functor is an isofibration. -/
theorem _root_.CategoryTheory.Limits.IsTerminal.nonempty_localTerminal {a b : D}
    (ha : IsTerminal a) (hb : IsTerminal b)
    {X : LooseArrow D} (H : IsTerminal X) (hs : IsTerminal X.src) (ht : IsTerminal X.tgt) :
    Nonempty (LocalTerminal a b) := by
  obtain ⟨p, e, -, -⟩ := X.exists_iso_of_isIsofibration (ha.uniqueUpToIso hs)
    (hb.uniqueUpToIso ht)
  exact ⟨ha.localTerminalOfLooseArrow hb (H.ofIso e.symm)⟩

/-- For an isofibration of loose arrows over their endpoints, finite products over the
chosen tight products are equivalent to finite products preserved by both endpoints. -/
theorem hasFiniteProducts_and_preservesFiniteProducts_src_tgt_iff
    [HasBinaryProducts D] [HasTerminal D] :
    (HasFiniteProducts (LooseArrow D) ∧ PreservesFiniteProducts (src D) ∧
      PreservesFiniteProducts (tgt D)) ↔
    (∀ {a b a' b' : D} (m : Loose a b) (n : Loose a' b'), Nonempty (LooseProduct m n)) ∧
      Nonempty (LocalTerminal (⊤_ D) (⊤_ D)) := by
  constructor
  · rintro ⟨h, hs, ht⟩
    refine ⟨fun {a b a' b'} m n => LooseProduct.nonempty_of_preservesLimit
      (X := ⟨a, b, m⟩) (Y := ⟨a', b', n⟩), ?_⟩
    exact terminalIsTerminal.nonempty_localTerminal terminalIsTerminal
      (X := ⊤_ (LooseArrow D)) terminalIsTerminal
      (terminalIsTerminal.isTerminalObj (src D) _) (terminalIsTerminal.isTerminalObj (tgt D) _)
  · rintro ⟨hP, hT⟩
    exact ⟨LooseArrow.hasFiniteProducts hP hT, LooseArrow.preservesFiniteProducts_src hP hT,
      LooseArrow.preservesFiniteProducts_tgt hP hT⟩

end Isofibration

end TauCeti
