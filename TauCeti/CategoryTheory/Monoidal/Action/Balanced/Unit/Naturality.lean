/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.OuterUnitCoherence

/-!
# Naturality inputs for a pair of strong bimodule functors

Keep both strong lineators and the separate scalar linearity and right exactness
of both functors. The binary product comparison is balanced using the inverse
right lineator of the first functor and inverse left lineator of the second.
This input is about the binary representing products, not the final unit square.

Reference: Greenough, arXiv:0911.4979v4, Proposition 4.11, printed pp. 24–25.
-/

public section
namespace CategoryTheory.RelativeBalancedTensor
open MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction

section Pair
variable {C D E M M' N N' P P' : Type*}
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E]
  [Category* M] [Category* M'] [Category* N] [Category* N']
  [Category* P] [Category* P']
  [MonoidalLeftAction C M] [MonoidalLeftAction C M']
  [MonoidalRightAction D M] [MonoidalRightAction D M']
  [MonoidalLeftAction D N] [MonoidalLeftAction D N']
  [MonoidalRightAction E N] [MonoidalRightAction E N']
  (f : M ⥤ M') (g : N ⥤ N')
  [f.LeftLinear C] [f.RightLinear D] [g.LeftLinear D] [g.RightLinear E]
  (U : M × N ⥤ P) (U' : M' × N' ⥤ P') (IP : P ⥤ P')
  (χ : U ⋙ IP ≅ f.prod g ⋙ U')

/-- The first generator coordinate uses the first functor's inverse right lineator. -/
@[expose] def pairFirstCoordinate (m : M) (d : D) (n : N) :
    IP.obj (U.obj (m ⊙ᵣ d, n)) ≅ U'.obj (f.obj m ⊙ᵣ d, g.obj n) :=
  χ.app (m ⊙ᵣ d, n) ≪≫ U'.mapIso
    (Iso.prod (Functor.RightLinear.μᵣIso f m d).symm (Iso.refl (g.obj n)))

/-- The second coordinate uses the second functor's inverse left lineator. -/
@[expose] def pairSecondCoordinate (m : M) (d : D) (n : N) :
    IP.obj (U.obj (m, d ⊙ₗ n)) ≅ U'.obj (f.obj m, d ⊙ₗ g.obj n) :=
  χ.app (m, d ⊙ₗ n) ≪≫ U'.mapIso
    (Iso.prod (Iso.refl (f.obj m)) (Functor.LeftLinear.μₗIso g d n).symm)

variable
  (b : ∀ (m : M) (d : D) (n : N), U.obj (m ⊙ᵣ d, n) ≅ U.obj (m, d ⊙ₗ n))
  (b' : ∀ (m : M') (d : D) (n : N'), U'.obj (m ⊙ᵣ d, n) ≅ U'.obj (m, d ⊙ₗ n))

/-- Balancedness of the actual induced binary product comparison, with both lineators. -/
structure PairBinaryNaturality : Prop where
  /-- The independently prescribed transport for this actual composite and balance. -/
  balanced (m : M) (d : D) (n : N) :
    IP.mapIso (b m d n) ≪≫ pairSecondCoordinate f g U U' IP χ m d n =
      pairFirstCoordinate f g U U' IP χ m d n ≪≫ b' (f.obj m) d (g.obj n)

section CompositeTransport
variable {Q Q' : Type*} [Category* Q] [Category* Q']
  (q : (M × D) × N ⥤ Q) (q' : (M' × D) × N' ⥤ Q') (IQ : Q ⥤ Q')
  (F G : Q ⥤ P) (F' G' : Q' ⥤ P')
  (r : q ⋙ F ≅ (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U)
  (l : q ⋙ G ≅ prod.associator M D N ⋙ (𝟭 M).prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (r' : q' ⋙ F' ≅ (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M').flip).prod
    (𝟭 N') ⋙ U')
  (l' : q' ⋙ G' ≅ prod.associator M' D N' ⋙ (𝟭 M').prod
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N')) ⋙ U')
  (ζ : q ⋙ IQ ≅ (f.prod (𝟭 D)).prod g ⋙ q')
  (δF : F ⋙ IP ≅ IQ ⋙ F') (δG : G ⋙ IP ≅ IQ ⋙ G')

/-- Independent generator comparisons for the two actual induced unit composites.
The induced product comparison is expressed through both functors and the actual
binary comparison, without imposing the final unit naturality square. -/
structure PairCompositeTransport : Prop where
  /-- The first prescribed balance, transferring the first acting object. -/
  first (m : M) (d : D) (n : N) :
    IP.map (r.hom.app ((m, d), n)) ≫ (pairFirstCoordinate f g U U' IP χ m d n).hom =
      δF.hom.app (q.obj ((m, d), n)) ≫ F'.map (ζ.hom.app ((m, d), n)) ≫
        r'.hom.app (((f.prod (𝟭 D)).prod g).obj ((m, d), n))
  /-- The independent second prescribed balance, transferring the second acting object. -/
  second (m : M) (d : D) (n : N) :
    IP.map (l.hom.app ((m, d), n)) ≫ (pairSecondCoordinate f g U U' IP χ m d n).hom =
      δG.hom.app (q.obj ((m, d), n)) ≫ G'.map (ζ.hom.app ((m, d), n)) ≫
        l'.hom.app (((f.prod (𝟭 D)).prod g).obj ((m, d), n))

variable (hb : PairBinaryNaturality f g U U' IP χ b b')
  (h : PairCompositeTransport f g U U' IP χ q q' IQ F G F' G' r l r' l' ζ δF δG)
  (η : F ≅ G) (η' : F' ≅ G')
  (hη : ∀ (m : M) (d : D) (n : N),
    η.hom.app (q.obj ((m, d), n)) ≫ l.hom.app ((m, d), n) =
      r.hom.app ((m, d), n) ≫ (b m d n).hom)
  (hη' : ∀ (m : M') (d : D) (n : N'),
    η'.hom.app (q'.obj ((m, d), n)) ≫ l'.hom.app ((m, d), n) =
      r'.hom.app ((m, d), n) ≫ (b' m d n).hom)

include hb h hη hη'

/-- Generator naturality is a consequence of binary balanced naturality and
separate induced composite transports, using naturality on the IQ comparison. -/
private theorem pairUnit_generator_natural (m : M) (d : D) (n : N) :
    IP.map (η.hom.app (q.obj ((m, d), n))) ≫ δG.hom.app (q.obj ((m, d), n)) =
      δF.hom.app (q.obj ((m, d), n)) ≫ η'.hom.app (IQ.obj (q.obj ((m, d), n))) := by
  have hbin := congrArg Iso.hom (hb.balanced m d n)
  dsimp only [Iso.trans, Functor.mapIso] at hbin
  apply (cancel_mono (G'.map (ζ.hom.app ((m, d), n)) ≫
    l'.hom.app (((f.prod (𝟭 D)).prod g).obj ((m, d), n)))).1
  simp only [Category.assoc]
  erw [← h.second]
  erw [← Category.assoc, ← IP.map_comp, hη, IP.map_comp, Category.assoc]
  erw [hbin]
  erw [← η'.hom.naturality_assoc]
  erw [hη']
  dsimp only [Functor.prod_obj, Functor.id_obj]
  exact (Category.assoc (IP.map (r.hom.app ((m, d), n)))
    (pairFirstCoordinate f g U U' IP χ m d n).hom
    (b' (f.obj m) d (g.obj n)).hom).symm.trans
    ((h.first m d n =≫ (b' (f.obj m) d (g.obj n)).hom).trans
      ((Category.assoc (δF.hom.app (q.obj ((m, d), n)))
        (F'.map (ζ.hom.app ((m, d), n)) ≫ r'.hom.app ((f.obj m, d), g.obj n))
        (b' (f.obj m) d (g.obj n)).hom).trans
        (δF.hom.app (q.obj ((m, d), n)) ≫=
          Category.assoc (F'.map (ζ.hom.app ((m, d), n)))
            (r'.hom.app ((f.obj m, d), g.obj n)) (b' (f.obj m) d (g.obj n)).hom)))

section FaithfulReflection
variable (k : Type*) [Semiring k]
  [Preadditive D] [Linear k D] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive Q] [Linear k Q]
  [Preadditive P'] [Linear k P']
  (β : UnitGeneratorBalance k q)
  (hF : (unitRestriction (P := P') q β).FullyFaithful)
  (hT : ((F ⋙ IP).Linear k ∧ PreservesFiniteColimits (F ⋙ IP)) ∧
    ((IQ ⋙ G').Linear k ∧ PreservesFiniteColimits (IQ ⋙ G')))

include hF hT

/-- Naturality of the lifted unit comparisons for the actual induced product paths.
Faithfulness is used with codomain P', retaining scalar linearity and right exactness. -/
theorem pairUnit_natural :
    Functor.whiskerRight η.hom IP ≫ δG.hom = δF.hom ≫ Functor.whiskerLeft IQ η'.hom := by
  let Fs : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P' ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨F ⋙ IP, hT.1⟩
  let Gs : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P' ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨IQ ⋙ G', hT.2⟩
  let τ₁ := Functor.whiskerRight η.hom IP ≫ δG.hom
  let τ₂ := δF.hom ≫ Functor.whiskerLeft IQ η'.hom
  have he : (unitRestriction (P := P') q β).map
      (ObjectProperty.homMk (X := Fs) (Y := Gs) τ₁) =
    (unitRestriction (P := P') q β).map
      (ObjectProperty.homMk (X := Fs) (Y := Gs) τ₂) := by
    apply UnitRestrictionHom.ext
    rw [unitRestriction_map_val, unitRestriction_map_val]
    dsimp only [ObjectProperty.homMk]
    ext ⟨⟨m, d⟩, n⟩
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app]
    exact pairUnit_generator_natural f g U U' IP χ b b' q q' IQ F G F' G'
      r l r' l' ζ δF δG hb h η η' hη hη' m d n
  exact congrArg (fun τ ↦ τ.hom) (hF.map_injective he)

end FaithfulReflection

end CompositeTransport

section Regularity
variable (k : Type*) [Semiring k]
  [Preadditive M] [Linear k M] [Preadditive M'] [Linear k M']
  [Preadditive N] [Linear k N] [Preadditive N'] [Linear k N']
  [f.Linear k] [PreservesFiniteColimits f] [g.Linear k] [PreservesFiniteColimits g]

/-- The supplied pair consists of strong scalar-linear right-exact bimodule functors.
Both native module structures are kept; mixed compatibility is imposed separately. -/
structure PairBimoduleCoherence
    (γM : UnitBimoduleExchange (C := C) (D := D) (M := M))
    (γM' : UnitBimoduleExchange (C := C) (D := D) (M := M'))
    (γN : UnitBimoduleExchange (C := D) (D := E) (M := N))
    (γN' : UnitBimoduleExchange (C := D) (D := E) (M := N')) : Prop where
  /-- Scalar linearity of the first supplied strong bimodule functor. -/
  linear_f : f.Linear k
  /-- Finite-colimit preservation of the first supplied strong bimodule functor. -/
  rex_f : PreservesFiniteColimits f
  /-- Scalar linearity of the second supplied strong bimodule functor. -/
  linear_g : g.Linear k
  /-- Finite-colimit preservation of the second supplied strong bimodule functor. -/
  rex_g : PreservesFiniteColimits g
  /-- Compatibility of the two indicated balances or bimodule lineators. -/
  mixed_f (c : C) (m : M) (d : D) :
    γM'.iso c (f.obj m) d ≪≫
        (MonoidalRightAction.actionRight M' d).mapIso (Functor.LeftLinear.μₗIso f c m) ≪≫
          Functor.RightLinear.μᵣIso f (c ⊙ₗ m) d =
      (MonoidalLeftAction.actionLeft M' c).mapIso (Functor.RightLinear.μᵣIso f m d) ≪≫
        Functor.LeftLinear.μₗIso f c (m ⊙ᵣ d) ≪≫ f.mapIso (γM.iso c m d)
  /-- Compatibility of the two indicated balances or bimodule lineators. -/
  mixed_g (d : D) (n : N) (e : E) :
    γN'.iso d (g.obj n) e ≪≫
        (MonoidalRightAction.actionRight N' e).mapIso (Functor.LeftLinear.μₗIso g d n) ≪≫
          Functor.RightLinear.μᵣIso g (d ⊙ₗ n) e =
      (MonoidalLeftAction.actionLeft N' d).mapIso (Functor.RightLinear.μᵣIso g n e) ≪≫
        Functor.LeftLinear.μₗIso g d (n ⊙ᵣ e) ≪≫ g.mapIso (γN.iso d n e)

end Regularity
end Pair
section ActualMiddleNaturality
variable {D M N P MD DN QL QR M' N' P' MD' DN' QL' QR' : Type*}
  [Category* D] [MonoidalCategory D]
  [Category* M] [MonoidalRightAction D M] [Category* N] [MonoidalLeftAction D N]
  [Category* P] [Category* MD] [Category* DN] [Category* QL] [Category* QR]
  [Category* M'] [MonoidalRightAction D M'] [Category* N'] [MonoidalLeftAction D N']
  [Category* P'] [Category* MD'] [Category* DN'] [Category* QL'] [Category* QR']
  {U : M × N ⥤ P} {qMD : M × D ⥤ MD} {qDN : D × N ⥤ DN}
  {qL : MD × N ⥤ QL} {qR : M × DN ⥤ QR}
  {U' : M' × N' ⥤ P'} {qMD' : M' × D ⥤ MD'} {qDN' : D × N' ⥤ DN'}
  {qL' : MD' × N' ⥤ QL'} {qR' : M' × DN' ⥤ QR'}
  (c : UnitCompositeData U qMD qDN qL qR)
  (c' : UnitCompositeData U' qMD' qDN' qL' qR')
  (k : Type*) [Semiring k]
  [Preadditive D] [Linear k D] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive QL] [Linear k QL]
  [Preadditive P] [Linear k P]
  [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N']
  [Preadditive QL'] [Linear k QL'] [Preadditive P'] [Linear k P']
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  [c'.firstFunctor.Linear k] [PreservesFiniteColimits c'.firstFunctor]
  [c'.secondFunctor.Linear k] [PreservesFiniteColimits c'.secondFunctor]
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (b' : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M').flip).prod
    (𝟭 N') ⋙ U' ≅ prod.associator M' D N' ⋙ (𝟭 M').prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N')) ⋙ U')
  (β : UnitGeneratorBalance k (qMD.prod (𝟭 N) ⋙ qL))
  (β' : UnitGeneratorBalance k (qMD'.prod (𝟭 N') ⋙ qL'))
  (h : c.BalancedComparisonData b β.first β.second)
  (h' : c'.BalancedComparisonData b' β'.first β'.second)
  (multiplicativity : ∀ (m : M) (e d : D) (n : N),
    b.app ((m ⊙ᵣ e, d), n) ≪≫ b.app ((m, e), d ⊙ₗ n) =
      U.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫
        b.app ((m, e ⊗ d), n) ≪≫ U.mapIso (Iso.prod (Iso.refl m) (αₗ e d n)))
  (multiplicativity' : ∀ (m : M') (e d : D) (n : N'),
    b'.app ((m ⊙ᵣ e, d), n) ≪≫ b'.app ((m, e), d ⊙ₗ n) =
      U'.mapIso (Iso.prod (αᵣ m e d).symm (Iso.refl n)) ≪≫
        b'.app ((m, e ⊗ d), n) ≪≫ U'.mapIso (Iso.prod (Iso.refl m) (αₗ e d n)))
  (hF : (unitRestriction (P := P) (qMD.prod (𝟭 N) ⋙ qL) β).FullyFaithful)
  (hF' : (unitRestriction (P := P') (qMD'.prod (𝟭 N') ⋙ qL') β').FullyFaithful)
  (f : M ⥤ M') (g : N ⥤ N') [f.RightLinear D] [g.LeftLinear D]
  (IP : P ⥤ P') (IQ : QL ⥤ QL')
  (χ : U ⋙ IP ≅ f.prod g ⋙ U')
  (ζ : (qMD.prod (𝟭 N) ⋙ qL) ⋙ IQ ≅
    (f.prod (𝟭 D)).prod g ⋙ (qMD'.prod (𝟭 N') ⋙ qL'))
  (δF : c.firstFunctor ⋙ IP ≅ IQ ⋙ c'.firstFunctor)
  (δG : c.secondFunctor ⋙ IP ≅ IQ ⋙ c'.secondFunctor)
  (hb : PairBinaryNaturality f g U U' IP χ
    (fun m d n ↦ b.app ((m, d), n)) (fun m d n ↦ b'.app ((m, d), n)))
  (ht : PairCompositeTransport f g U U' IP χ
    (qMD.prod (𝟭 N) ⋙ qL) (qMD'.prod (𝟭 N') ⋙ qL') IQ
    c.firstFunctor c.secondFunctor c'.firstFunctor c'.secondFunctor
    c.firstComparison c.secondComparison c'.firstComparison c'.secondComparison ζ δF δG)
  (hFN : (unitRestriction (P := P') (qMD.prod (𝟭 N) ⋙ qL) β).FullyFaithful)
  (hT : ((c.firstFunctor ⋙ IP).Linear k ∧ PreservesFiniteColimits (c.firstFunctor ⋙ IP)) ∧
    ((IQ ⋙ c'.secondFunctor).Linear k ∧ PreservesFiniteColimits (IQ ⋙ c'.secondFunctor)))

include ht hb hFN hT

/-- Naturality of the actual middle-unit lifts for a pair of strong module functors.
The functors may in particular carry coherent strong exterior bimodule lineators.
Only binary balanced naturality and the separate underlying product comparisons
are inputs; the unit square follows by the transformation representing property. -/
theorem UnitCompositeData.middleUnitIso_natural :
    Functor.whiskerRight (c.middleUnitIso k b β h multiplicativity hF).hom IP ≫ δG.hom =
      δF.hom ≫ Functor.whiskerLeft IQ (c'.middleUnitIso k b' β' h' multiplicativity' hF').hom := by
  apply pairUnit_natural f g U U' IP χ
    (fun m d n ↦ b.app ((m, d), n)) (fun m d n ↦ b'.app ((m, d), n))
    (qMD.prod (𝟭 N) ⋙ qL) (qMD'.prod (𝟭 N') ⋙ qL') IQ
    c.firstFunctor c.secondFunctor c'.firstFunctor c'.secondFunctor
    c.firstComparison c.secondComparison c'.firstComparison c'.secondComparison ζ δF δG hb ht
    (c.middleUnitIso k b β h multiplicativity hF)
    (c'.middleUnitIso k b' β' h' multiplicativity' hF') _ _ k β hFN hT
  · intro m d n
    apply (cancel_epi (c.firstComparison.inv.app ((m, d), n))).1
    erw [Iso.inv_hom_id_app_assoc]
    exact c.middleUnitIso_app k b β h multiplicativity hF m d n
  · intro m d n
    apply (cancel_epi (c'.firstComparison.inv.app ((m, d), n))).1
    erw [Iso.inv_hom_id_app_assoc]
    exact c'.middleUnitIso_app k b' β' h' multiplicativity' hF' m d n

end ActualMiddleNaturality

section IdentityNaturality
variable {T T' Q Q' P P' : Type*}
  [Category* T] [Category* T'] [Category* Q] [Category* Q'] [Category* P] [Category* P']
  (q : T ⥤ Q) (q' : T' ⥤ Q') (w : T ⥤ T') (IP : P ⥤ P') (IQ : Q ⥤ Q')
  (F G : Q ⥤ P) (F' G' : Q' ⥤ P') (W : T ⥤ P) (W' : T' ⥤ P')
  (r : q ⋙ F ≅ W) (l : q ⋙ G ≅ W) (r' : q' ⋙ F' ≅ W') (l' : q' ⋙ G' ≅ W')
  (ζ : q ⋙ IQ ≅ w ⋙ q') (δF : F ⋙ IP ≅ IQ ⋙ F') (δG : G ⋙ IP ≅ IQ ⋙ G')
  (Γ : ∀ z : T, IP.obj (W.obj z) ≅ W'.obj (w.obj z))

/-- Separate common-coordinate transports of the two actual induced outer composites. -/
structure OuterCompositeNaturality : Prop where
  /-- The first prescribed balance, transferring the first acting object. -/
  first (z : T) : IP.map (r.hom.app z) ≫ (Γ z).hom =
    δF.hom.app (q.obj z) ≫ F'.map (ζ.hom.app z) ≫ r'.hom.app (w.obj z)
  /-- The independent second prescribed balance, transferring the second acting object. -/
  second (z : T) : IP.map (l.hom.app z) ≫ (Γ z).hom =
    δG.hom.app (q.obj z) ≫ G'.map (ζ.hom.app z) ≫ l'.hom.app (w.obj z)

variable (h : OuterCompositeNaturality q q' w IP IQ F G F' G' W W' r l r' l' ζ δF δG Γ)
  (η : F ≅ G) (η' : F' ≅ G')
  (hη : ∀ z : T, η.hom.app (q.obj z) ≫ l.hom.app z = r.hom.app z)
  (hη' : ∀ z : T', η'.hom.app (q'.obj z) ≫ l'.hom.app z = r'.hom.app z)

include h hη hη'

/-- Identity-coordinate comparisons are natural on generators without assuming the final square. -/
private theorem outerUnit_generator_natural (z : T) :
    IP.map (η.hom.app (q.obj z)) ≫ δG.hom.app (q.obj z) =
      δF.hom.app (q.obj z) ≫ η'.hom.app (IQ.obj (q.obj z)) := by
  apply (cancel_mono (G'.map (ζ.hom.app z) ≫ l'.hom.app (w.obj z))).1
  simp only [Category.assoc]
  erw [← h.second]
  erw [← Category.assoc, ← IP.map_comp, hη]
  erw [← η'.hom.naturality_assoc, hη']
  exact h.first z

end IdentityNaturality

section OuterFaithfulNaturality
variable {C D A M N Q P T' Q' P' : Type*}
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* A] [MonoidalRightAction C A]
  [Category* M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [Category* N] [MonoidalLeftAction D N] [Category* Q] [Category* P]
  [Category* T'] [Category* Q'] [Category* P']
  (k : Type*) [Semiring k]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive A] [Linear k A] [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N] [Preadditive Q] [Linear k Q]
  [Preadditive P] [Linear k P]
  [Preadditive P'] [Linear k P']
  (q : (A × M) × N ⥤ Q) (β : OuterGeneratorBalance (C := C) (D := D) k q)
  (F G : Q ⥤ P) [F.Linear k] [PreservesFiniteColimits F]
  [G.Linear k] [PreservesFiniteColimits G]
  (W : (A × M) × N ⥤ P) (r : q ⋙ F ≅ W) (l : q ⋙ G ≅ W)
  (hc : OuterComparisonData q β r l) (hF : (outerRestriction (P := P) q β).FullyFaithful)
  (q' : T' ⥤ Q') (w : (A × M) × N ⥤ T') (IP : P ⥤ P') (IQ : Q ⥤ Q')
  (F' G' : Q' ⥤ P')
  (W' : T' ⥤ P') (r' : q' ⋙ F' ≅ W') (l' : q' ⋙ G' ≅ W')
  (ζ : q ⋙ IQ ≅ w ⋙ q') (δF : F ⋙ IP ≅ IQ ⋙ F') (δG : G ⋙ IP ≅ IQ ⋙ G')
  (Γ : ∀ z : (A × M) × N, IP.obj (W.obj z) ≅ W'.obj (w.obj z))
  (ht : OuterCompositeNaturality q q' w IP IQ F G F' G' W W' r l r' l' ζ δF δG Γ)
  (η' : F' ≅ G') (hη' : ∀ z : T', η'.hom.app (q'.obj z) ≫ l'.hom.app z = r'.hom.app z)
  (hFN : (outerRestriction (P := P') q β).FullyFaithful)
  (hT : ((F ⋙ IP).Linear k ∧ PreservesFiniteColimits (F ⋙ IP)) ∧
    ((IQ ⋙ G').Linear k ∧ PreservesFiniteColimits (IQ ⋙ G')))

include ht hη' hFN hT

/-- Naturality of the canonical outer lift, reflected through the qualified source with codomain P'.
The target identity-coordinate computation is supplied by the target outer-unit lift. -/
theorem canonicalOuterIso_natural :
    Functor.whiskerRight (canonicalOuterIso q β r l hc hF).hom IP ≫ δG.hom =
      δF.hom ≫ Functor.whiskerLeft IQ η'.hom := by
  let η := canonicalOuterIso q β r l hc hF
  have hη : ∀ z : (A × M) × N, η.hom.app (q.obj z) ≫ l.hom.app z = r.hom.app z := by
    intro z
    apply (cancel_epi (r.inv.app z)).1
    erw [Iso.inv_hom_id_app]
    exact canonicalOuterIso_app q β r l hc hF z
  let Fs : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P' ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨F ⋙ IP, hT.1⟩
  let Gs : (ObjectProperty.FullSubcategory (fun H : Q ⥤ P' ↦ H.Linear k ∧ PreservesFiniteColimits H)) :=
    ⟨IQ ⋙ G', hT.2⟩
  let τ₁ := Functor.whiskerRight η.hom IP ≫ δG.hom
  let τ₂ := δF.hom ≫ Functor.whiskerLeft IQ η'.hom
  have he : (outerRestriction (P := P') q β).map
      (ObjectProperty.homMk (X := Fs) (Y := Gs) τ₁) =
    (outerRestriction (P := P') q β).map
      (ObjectProperty.homMk (X := Fs) (Y := Gs) τ₂) := by
    apply OuterRestrictionHom.ext
    rw [outerRestriction_map_val, outerRestriction_map_val]
    dsimp only [ObjectProperty.homMk]
    ext z
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    exact outerUnit_generator_natural q q' w IP IQ F G F' G' W W' r l r' l' ζ δF δG Γ
      ht η η' hη hη' z
  exact congrArg (fun τ ↦ τ.hom) (hFN.map_injective he)

end OuterFaithfulNaturality

section OuterPairCoordinates
variable {C E M N M' N' P P' : Type*}
  [Category* C] [MonoidalCategory C] [Category* E] [MonoidalCategory E]
  [Category* M] [Category* N] [Category* M'] [Category* N'] [Category* P] [Category* P']
  (f : M ⥤ M') (g : N ⥤ N') (U : M × N ⥤ P) (U' : M' × N' ⥤ P')
  (IP : P ⥤ P') (χ : U ⋙ IP ≅ f.prod g ⋙ U')

/-- The left outer pair coordinate is computed from IP's inverse strong left lineator and χ. -/
@[expose] def leftOuterPairCoordinate [MonoidalLeftAction C P] [MonoidalLeftAction C P']
    [IP.LeftLinear C] (c : C) (m : M) (n : N) :
    IP.obj (c ⊙ₗ U.obj (m, n)) ≅ c ⊙ₗ U'.obj (f.obj m, g.obj n) :=
  (Functor.LeftLinear.μₗIso IP c (U.obj (m, n))).symm ≪≫
    (MonoidalLeftAction.actionLeft P' c).mapIso (χ.app (m, n))

/-- The right outer pair coordinate uses IP's inverse strong right lineator and the same χ. -/
@[expose] def rightOuterPairCoordinate [MonoidalRightAction E P] [MonoidalRightAction E P']
    [IP.RightLinear E] (m : M) (n : N) (e : E) :
    IP.obj (U.obj (m, n) ⊙ᵣ e) ≅ U'.obj (f.obj m, g.obj n) ⊙ᵣ e :=
  (Functor.RightLinear.μᵣIso IP (U.obj (m, n)) e).symm ≪≫
    (MonoidalRightAction.actionRight P' e).mapIso (χ.app (m, n))

end OuterPairCoordinates

section ActualLeftOuterNaturality
variable {C D M N P CM QL QR M' N' P' CM' QL' QR' : Type*}
  [Category* C] [Category* D] [Category* M] [Category* N]
  [Category* P] [Category* CM] [Category* QL] [Category* QR]
  [Category* M'] [Category* N'] [Category* P'] [Category* CM']
  [Category* QL'] [Category* QR']
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [MonoidalLeftAction D N']
  [MonoidalLeftAction C P] [MonoidalLeftAction C P']
  {U : M × N ⥤ P} {qCM : C × M ⥤ CM} {qL : CM × N ⥤ QL} {qR : C × P ⥤ QR}
  {U' : M' × N' ⥤ P'} {qCM' : C × M' ⥤ CM'} {qL' : CM' × N' ⥤ QL'}
  {qR' : C × P' ⥤ QR'}
  (c : LeftOuterCompositeData U qCM qL qR) (c' : LeftOuterCompositeData U' qCM' qL' qR')
  (k : Type*) [Semiring k]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive QL] [Linear k QL] [Preadditive P] [Linear k P]
  [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N']
  [Preadditive QL'] [Linear k QL'] [Preadditive P'] [Linear k P']
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  [c'.firstFunctor.Linear k] [PreservesFiniteColimits c'.firstFunctor]
  [c'.secondFunctor.Linear k] [PreservesFiniteColimits c'.secondFunctor]
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (b' : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M').flip).prod
    (𝟭 N') ⋙ U' ≅ prod.associator M' D N' ⋙ (𝟭 M').prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N')) ⋙ U')
  (β : OuterGeneratorBalance (C := C) (D := D) k (qCM.prod (𝟭 N) ⋙ qL))
  (β' : OuterGeneratorBalance (C := C) (D := D) k (qCM'.prod (𝟭 N') ⋙ qL'))
  (hc : c.BalancedComparisonData b β.first β.second)
  (hc' : c'.BalancedComparisonData b' β'.first β'.second)
  (hF : (outerRestriction (P := P) (qCM.prod (𝟭 N) ⋙ qL) β).FullyFaithful)
  (hF' : (outerRestriction (P := P') (qCM'.prod (𝟭 N') ⋙ qL') β').FullyFaithful)
  (f : M ⥤ M') (g : N ⥤ N') (IP : P ⥤ P') (IQ : QL ⥤ QL')
  [IP.LeftLinear C]
  (χ : U ⋙ IP ≅ f.prod g ⋙ U')
  (ζ : (qCM.prod (𝟭 N) ⋙ qL) ⋙ IQ ≅ ((𝟭 C).prod f).prod g ⋙ (qCM'.prod (𝟭 N') ⋙ qL'))
  (δF : c.firstFunctor ⋙ IP ≅ IQ ⋙ c'.firstFunctor)
  (δG : c.secondFunctor ⋙ IP ≅ IQ ⋙ c'.secondFunctor)
  (ht : OuterCompositeNaturality (qCM.prod (𝟭 N) ⋙ qL) (qCM'.prod (𝟭 N') ⋙ qL') (((𝟭 C).prod f).prod g) IP IQ
    c.firstFunctor c.secondFunctor c'.firstFunctor c'.secondFunctor
    (prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)) (prod.associator C M' N' ⋙ (𝟭 C).prod U' ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P'))
    c.firstComparison c.secondComparison c'.firstComparison c'.secondComparison ζ δF δG
    (fun z ↦ leftOuterPairCoordinate f g U U' IP χ z.1.1 z.1.2 z.2))
  (hFN : (outerRestriction (P := P') (qCM.prod (𝟭 N) ⋙ qL) β).FullyFaithful)
  (hT : ((c.firstFunctor ⋙ IP).Linear k ∧ PreservesFiniteColimits (c.firstFunctor ⋙ IP)) ∧
    ((IQ ⋙ c'.secondFunctor).Linear k ∧ PreservesFiniteColimits (IQ ⋙ c'.secondFunctor)))

include ht hFN hT

/-- Naturality of the actual left outer-unit comparisons for both functors.
The common generator transport is computed from the strong exterior IP lineator and χ. -/
theorem LeftOuterCompositeData.leftOuterUnitIso_natural :
    Functor.whiskerRight (c.leftOuterUnitIso b k β hc hF).hom IP ≫ δG.hom =
      δF.hom ≫ Functor.whiskerLeft IQ (c'.leftOuterUnitIso b' k β' hc' hF').hom := by
  apply canonicalOuterIso_natural k (qCM.prod (𝟭 N) ⋙ qL) β c.firstFunctor c.secondFunctor
    (prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)) c.firstComparison c.secondComparison (c.toOuterComparisonData b k β hc) hF
    (qCM'.prod (𝟭 N') ⋙ qL') (((𝟭 C).prod f).prod g) IP IQ c'.firstFunctor c'.secondFunctor
    (prod.associator C M' N' ⋙ (𝟭 C).prod U' ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P')) c'.firstComparison c'.secondComparison ζ δF δG
    (fun z ↦ leftOuterPairCoordinate f g U U' IP χ z.1.1 z.1.2 z.2)
    ht (c'.leftOuterUnitIso b' k β' hc' hF') _ hFN hT
  intro ⟨⟨a, m⟩, n⟩
  apply (cancel_epi (c'.firstComparison.inv.app ((a, m), n))).1
  erw [Iso.inv_hom_id_app]
  exact c'.leftOuterUnitIso_app b' k β' hc' hF' a m n

end ActualLeftOuterNaturality

section ActualRightOuterNaturality
variable {E D M N P NE QL QR M' N' P' NE' QL' QR' : Type*}
  [Category* E] [Category* D] [Category* M] [Category* N]
  [Category* P] [Category* NE] [Category* QL] [Category* QR]
  [Category* M'] [Category* N'] [Category* P'] [Category* NE']
  [Category* QL'] [Category* QR']
  [MonoidalCategory E] [MonoidalCategory D]
  [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalRightAction E N]
  [MonoidalRightAction D M'] [MonoidalLeftAction D N'] [MonoidalRightAction E N']
  [MonoidalRightAction E P] [MonoidalRightAction E P']
  {U : M × N ⥤ P} {qNE : N × E ⥤ NE} {qL : P × E ⥤ QL} {qR : M × NE ⥤ QR}
  {U' : M' × N' ⥤ P'} {qNE' : N' × E ⥤ NE'} {qL' : P' × E ⥤ QL'}
  {qR' : M' × NE' ⥤ QR'}
  (c : RightOuterCompositeData U qNE qL qR) (c' : RightOuterCompositeData U' qNE' qL' qR')
  (k : Type*) [Semiring k]
  [Preadditive E] [Linear k E] [Preadditive D] [Linear k D]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive QL] [Linear k QL] [Preadditive P] [Linear k P]
  [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N']
  [Preadditive QL'] [Linear k QL'] [Preadditive P'] [Linear k P']
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  [c'.firstFunctor.Linear k] [PreservesFiniteColimits c'.firstFunctor]
  [c'.secondFunctor.Linear k] [PreservesFiniteColimits c'.secondFunctor]
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)
  (b' : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M').flip).prod
    (𝟭 N') ⋙ U' ≅ prod.associator M' D N' ⋙ (𝟭 M').prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N')) ⋙ U')
  (β : OuterGeneratorBalance (C := D) (D := E) k (U.prod (𝟭 E) ⋙ qL))
  (β' : OuterGeneratorBalance (C := D) (D := E) k (U'.prod (𝟭 E) ⋙ qL'))
  (hc : c.BalancedComparisonData b β.first β.second)
  (hc' : c'.BalancedComparisonData b' β'.first β'.second)
  (hF : (outerRestriction (P := P) (U.prod (𝟭 E) ⋙ qL) β).FullyFaithful)
  (hF' : (outerRestriction (P := P') (U'.prod (𝟭 E) ⋙ qL') β').FullyFaithful)
  (f : M ⥤ M') (g : N ⥤ N') (IP : P ⥤ P') (IQ : QL ⥤ QL')
  [IP.RightLinear E]
  (χ : U ⋙ IP ≅ f.prod g ⋙ U')
  (ζ : (U.prod (𝟭 E) ⋙ qL) ⋙ IQ ≅ (f.prod g).prod (𝟭 E) ⋙ (U'.prod (𝟭 E) ⋙ qL'))
  (δF : c.firstFunctor ⋙ IP ≅ IQ ⋙ c'.firstFunctor)
  (δG : c.secondFunctor ⋙ IP ≅ IQ ⋙ c'.secondFunctor)
  (ht : OuterCompositeNaturality (U.prod (𝟭 E) ⋙ qL) (U'.prod (𝟭 E) ⋙ qL') ((f.prod g).prod (𝟭 E)) IP IQ
    c.firstFunctor c.secondFunctor c'.firstFunctor c'.secondFunctor
    (U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip) (U'.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P').flip)
    c.firstComparison c.secondComparison c'.firstComparison c'.secondComparison ζ δF δG
    (fun z ↦ rightOuterPairCoordinate f g U U' IP χ z.1.1 z.1.2 z.2))
  (hFN : (outerRestriction (P := P') (U.prod (𝟭 E) ⋙ qL) β).FullyFaithful)
  (hT : ((c.firstFunctor ⋙ IP).Linear k ∧ PreservesFiniteColimits (c.firstFunctor ⋙ IP)) ∧
    ((IQ ⋙ c'.secondFunctor).Linear k ∧ PreservesFiniteColimits (IQ ⋙ c'.secondFunctor)))

include ht hFN hT

/-- Naturality of the actual right outer-unit comparisons for both functors.
The common generator transport is computed from the strong exterior IP lineator and χ. -/
theorem RightOuterCompositeData.rightOuterUnitIso_natural :
    Functor.whiskerRight (c.rightOuterUnitIso b k β hc hF).hom IP ≫ δG.hom =
      δF.hom ≫ Functor.whiskerLeft IQ (c'.rightOuterUnitIso b' k β' hc' hF').hom := by
  apply canonicalOuterIso_natural k (U.prod (𝟭 E) ⋙ qL) β c.firstFunctor c.secondFunctor
    (U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip) c.firstComparison c.secondComparison (c.toOuterComparisonData b k β hc) hF
    (U'.prod (𝟭 E) ⋙ qL') ((f.prod g).prod (𝟭 E)) IP IQ c'.firstFunctor c'.secondFunctor
    (U'.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P').flip) c'.firstComparison c'.secondComparison ζ δF δG
    (fun z ↦ rightOuterPairCoordinate f g U U' IP χ z.1.1 z.1.2 z.2)
    ht (c'.rightOuterUnitIso b' k β' hc' hF') _ hFN hT
  intro ⟨⟨a, m⟩, n⟩
  apply (cancel_epi (c'.firstComparison.inv.app ((a, m), n))).1
  erw [Iso.inv_hom_id_app]
  exact c'.rightOuterUnitIso_app b' k β' hc' hF' a m n

end ActualRightOuterNaturality

end CategoryTheory.RelativeBalancedTensor
