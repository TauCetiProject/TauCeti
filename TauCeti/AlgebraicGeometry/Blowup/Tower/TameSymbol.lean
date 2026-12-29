/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Scheme.TameKernel
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Point.CodimensionOne
import TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Tame symbols of finite order under blowups of closed points

Let `X` be a regular integral scheme of dimension at most two and let `c` be a class in Milnor `K₂`
of its function field whose tame symbols at the codimension-one points of `X` all have finite
order. Assume that the residue fields at the points of codimension two have torsion unit groups, as
the finite fields do. Then the tame symbol of `c` has finite order for every discrete valuation
ring of the function field which has a centre on `X`
(`AlgebraicGeometry.Scheme.isOfFinAddOrder_tameHom_of_specMap_comp_eq`), not only for the local
rings of `X`.

The main step is the blowup of a closed point `p` of codimension two. The only new codimension-one
point is the generic point of the exceptional curve, a projective line over `κ(p)`. By tame
reciprocity the tame symbol there has no zeros or poles on that line, so it is algebraic over
`κ(p)` (`AlgebraicGeometry.Scheme.Hom.isIntegralElem_coe_tameHom_genericPoint`), and therefore has
finite order. A discrete valuation ring centred at a point of codimension two either has a residue
field algebraic over that of its centre, where the claim is immediate, or its centre moves to a
point of codimension at most one after finitely many such blowups.

## Main result

* `AlgebraicGeometry.Scheme.isOfFinAddOrder_tameHom_of_specMap_comp_eq`: if all tame symbols of
  a class at the codimension-one points of `X` have finite order, then so has its tame symbol for
  every discrete valuation ring of the function field with a centre on `X`.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §3.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §§8.1, 8.3.
-/

public section

open AlgebraicGeometry CategoryTheory Order TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- Away from the exceptional curve, the tame symbols of a class on the blowup of a closed point `p`
are those on `X`, so they have finite order if the latter do. -/
private theorem isOfFinAddOrder_tameHom_blowupToBase_of_ne {p : X} (hp : IsClosed ({p} : Set X))
    [IsIntegral (X.fromSpecResidueField p).ker.blowup]
    [IsDominant (X.fromSpecResidueField p).ker.blowupToBase]
    {c : TauCeti.MilnorK.degree X.functionField 2}
    (hc : ∀ (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)],
      coheight x = 1 → IsOfFinAddOrder (X.tameHom x c))
    {y : (X.fromSpecResidueField p).ker.blowup}
    [IsDiscreteValuationRing ((X.fromSpecResidueField p).ker.blowup.presheaf.stalk y)]
    (hy : coheight y = 1) (hyp : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) :
    IsOfFinAddOrder ((X.fromSpecResidueField p).ker.blowup.tameHom y
      (TauCeti.MilnorK.degreeMap (X.fromSpecResidueField p).ker.blowupToBase.functionFieldMap.hom
        2 c)) := by
  let π := (X.fromSpecResidueField p).ker.blowupToBase
  have : IsIso (π.stalkMap y) := π.isIso_stalkMap_of_mem_isoLocus
    (IdealSheafData.mem_isoLocus_blowupToBase_ker_fromSpecResidueField hp hyp)
  have : IsDiscreteValuationRing (X.presheaf.stalk (π y)) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (asIso (π.stalkMap y)).commRingCatIsoToRingEquiv.symm
  rw [π.tameHom_functionFieldMap]
  exact AddMonoidHom.isOfFinAddOrder _ (hc (π y)
    ((IdealSheafData.coheight_blowupToBase_ker_fromSpecResidueField_apply hp hyp).trans hy))

/-- **Tame symbols of finite order on a blowup.** Let `p` be a closed regular point of codimension
two of `X` whose residue field has torsion unit group. If all tame symbols of a class at the
codimension-one points of `X` have finite order, then so have its tame symbols at the
codimension-one points of the blowup of `p`, including the generic point of the exceptional
curve. -/
private theorem isOfFinAddOrder_tameHom_blowupToBase [IsLocallyNoetherian X] {p : X}
    (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hX : ∀ x : X, coheight x ≤ 2)
    [IsIntegral (X.fromSpecResidueField p).ker.blowup]
    [IsNormalScheme (X.fromSpecResidueField p).ker.blowup]
    [IsDominant (X.fromSpecResidueField p).ker.blowupToBase]
    (hκ : IsMulTorsion (X.residueField p)ˣ)
    {c : TauCeti.MilnorK.degree X.functionField 2}
    (hc : ∀ (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)],
      coheight x = 1 → IsOfFinAddOrder (X.tameHom x c))
    (y : (X.fromSpecResidueField p).ker.blowup)
    [IsDiscreteValuationRing ((X.fromSpecResidueField p).ker.blowup.presheaf.stalk y)]
    (hy : coheight y = 1) :
    IsOfFinAddOrder ((X.fromSpecResidueField p).ker.blowup.tameHom y
      (TauCeti.MilnorK.degreeMap (X.fromSpecResidueField p).ker.blowupToBase.functionFieldMap.hom
        2 c)) := by
  let P := (X.fromSpecResidueField p).ker
  let π := P.blowupToBase
  by_cases hyp : π y = p
  swap
  · exact isOfFinAddOrder_tameHom_blowupToBase_of_ne hp hc hy hyp
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨e, -, -⟩ :=
    IdealSheafData.exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  let i := e.hom ≫ (P.comap π).subschemeι
  have : IsIntegral (P.comap π).subscheme := .of_isIso e.hom
  have hyi : i (genericPoint (projectiveLine (X.residueField p))) = y := by
    have hgen : e.hom (genericPoint (projectiveLine (X.residueField p))) =
        genericPoint (P.comap π).subscheme := e.hom.genericPoint_eq_of_isDominant
    rw [Scheme.Hom.comp_apply, hgen]
    exact (IdealSheafData.eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq
      hp hdim ⟨y, hy⟩ hyp).symm
  subst hyi
  have hint := π.isIntegralElem_coe_tameHom_genericPoint
    (projectiveLine.isCurveOver (X.residueField p)).topologicalKrullDim_eq_one.le i hy
    (fun _ ↦ IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hp hdim hX _)
    (TauCeti.MilnorK.degreeMap π.functionFieldMap.hom 2 c) fun z _ hz hne ↦
      isOfFinAddOrder_tameHom_blowupToBase_of_ne hp hc hz fun hzp ↦ hne <| congrArg Subtype.val <|
        (IdealSheafData.existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
          hp hdim).unique (y₁ := ⟨z, hz⟩) (y₂ := ⟨_, hy⟩) hzp hyp
  let := (π.residueFieldMap (i (genericPoint (projectiveLine (X.residueField p))))).hom.toAlgebra
  have hκ' : IsMulTorsion
      (X.residueField (π (i (genericPoint (projectiveLine (X.residueField p))))))ˣ := by
    rw [hyp]
    exact hκ
  rw [← ofMul_toMul (Scheme.tameHom _ _ _), isOfFinAddOrder_ofMul_iff, ← Units.isOfFinOrder_val]
  exact (IsIntegral.isAlgebraic hint).isOfFinOrder_of_isMulTorsion_units hκ' (Units.ne_zero _)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

/-- Let `X` be a regular integral scheme of dimension at most two, and `Y` the top of a tower of
blowups of closed points of codimension two. If the residue fields at the points of codimension two
of `X` have torsion unit groups and all tame symbols of a class at the codimension-one points of `X`
have finite order, then the same holds on `Y`. -/
private theorem isMulTorsion_units_and_isOfFinAddOrder_tameHom [IsIntegral X]
    [IsRegular X] (hX : topologicalKrullDim X ≤ 2)
    (hκ : ∀ x : X, coheight x = 2 → IsMulTorsion (X.residueField x)ˣ)
    {c : MilnorK.degree X.functionField 2}
    (hc : ∀ (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)],
      coheight x = 1 → IsOfFinAddOrder (X.tameHom x c))
    (hT : IsRegularPointTower X T) :
    (∀ y : Y, coheight y = 2 → IsMulTorsion (Y.residueField y)ˣ) ∧
    ∀ [IsIntegral Y] [IsDominant T.toBase] (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)],
      coheight y = 1 →
        IsOfFinAddOrder (Y.tameHom y (MilnorK.degreeMap T.toBase.functionFieldMap.hom 2 c)) := by
  induction hT with
  | nil =>
    refine ⟨hκ, fun y _ hy ↦ ?_⟩
    have hid : (BlowupTower.nil (X := X)).toBase.functionFieldMap.hom = RingHom.id _ := by
      simp [toBase_nil]
    rw [hid, MilnorK.degreeMap_id]
    exact hc y hy
  | @snoc n Y T hT p hp hreg hdim ih =>
    have := hT.isIntegral
    have := hT.isRegular
    have := hT.isModification_toBase
    have := T.isLocallyNoetherian
    have hT' := hT.snoc p hp hreg hdim
    have h1 := hT'.isIntegral
    have h2 := hT'.isRegular
    have hP := Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace
      (Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top (p := p)
        (by rw [hdim]; norm_num))
    rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p] at h1 h2 hP ⊢
    have hdimY : topologicalKrullDim Y ≤ 2 :=
      (IsModification.topologicalKrullDim_le T.toBase).trans hX
    have hcoY (y : Y) : coheight y ≤ 2 :=
      WithBot.coe_le_coe.1 ((coheight_le_topologicalKrullDim y).trans hdimY)
    have hp2 : coheight p = 2 := Scheme.coheight_eq_of_ringKrullDim_stalk_eq hdim
    let P := (Y.fromSpecResidueField p).ker
    refine ⟨fun z hz ↦ ?_, fun z _ hz ↦ ?_⟩
    · have hzc : IsClosed {z} :=
        isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2)
          ((IsModification.topologicalKrullDim_le P.blowupToBase).trans hdimY) hz.ge
      refine P.blowupToBase.isMulTorsion_units_residueField_of_isClosed hzc (ih.1 _ ?_)
      by_cases hzp : P.blowupToBase z = p
      · rw [hzp, hp2]
      · exact (Scheme.IdealSheafData.coheight_blowupToBase_ker_fromSpecResidueField_apply
          hp hzp).trans hz
    · have h := Scheme.isOfFinAddOrder_tameHom_blowupToBase hp hdim hcoY (ih.1 p hp2)
        (fun y _ hy ↦ ih.2 y hy) z hz
      rw [MilnorK.degreeMap_degreeMap] at h
      have hmap : (T.snoc P).toBase.functionFieldMap.hom =
          P.blowupToBase.functionFieldMap.hom.comp T.toBase.functionFieldMap.hom := by
        rw [← CommRingCat.hom_comp, ← Scheme.Hom.functionFieldMap_comp]
        simp only [toBase_snoc, P]
      rwa [hmap]

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

namespace AlgebraicGeometry.Scheme

open IsLocalRing TauCeti

variable {X : Scheme.{u}} [IsIntegral X] {V : Type u} [CommRing V] [IsDomain V]
  [IsDiscreteValuationRing V] [Algebra V X.functionField] [IsFractionRing V X.functionField]

omit [IsFractionRing V X.functionField] in
/-- Let `π : Y ⟶ X` identify the function fields and let `t : Spec V ⟶ Y`. If `t ≫ π` is compatible
with the embedding of `V` in the function field of `X`, then so is `t`. -/
private theorem algebraMap_stalkClosedPointTo_of_comp {Y : Scheme.{u}} [IsIntegral Y] (π : Y ⟶ X)
    [IsDominant π] [IsIso π.functionFieldMap] (t : Spec (.of V) ⟶ Y)
    (ht : ∀ a, algebraMap V X.functionField (stalkClosedPointTo (t ≫ π) a) =
      algebraMap _ X.functionField a) (a : Y.presheaf.stalk (t (closedPoint (CommRingCat.of V)))) :
    algebraMap V X.functionField (stalkClosedPointTo t a) =
      inv π.functionFieldMap (algebraMap _ Y.functionField a) := by
  let z : Y := t (closedPoint (CommRingCat.of V))
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk (π z))
    (inv π.functionFieldMap (algebraMap _ Y.functionField a))
  have hc0 : algebraMap _ X.functionField c ≠ 0 := by simpa using nonZeroDivisors.ne_zero hc
  have hmul : a * π.stalkMap z c = π.stalkMap z b := by
    apply FaithfulSMul.algebraMap_injective _ Y.functionField
    have h := congrArg π.functionFieldMap ((div_eq_iff hc0).1 hbc)
    rw [map_mul, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply] at h
    rw [map_mul]
    exact ((π.functionFieldMap_algebraMap_stalk z b).symm.trans
      (h.trans (congrArg _ (π.functionFieldMap_algebraMap_stalk z c)))).symm
  have h := congrArg (fun x ↦ algebraMap V X.functionField (stalkClosedPointTo t x)) hmul
  simp only [map_mul] at h
  have hst (x : X.presheaf.stalk (π z)) :
      algebraMap V X.functionField (stalkClosedPointTo t (π.stalkMap z x)) =
        algebraMap _ X.functionField x :=
    (congrArg _ (stalkClosedPointTo_comp_apply t π x).symm).trans (ht x)
  rw [hst, hst] at h
  exact ((eq_div_iff hc0).2 h).trans hbc

/-- Let `π : Y ⟶ X` identify the function fields, with `Y` regular, and let `V` be a discrete
valuation ring of the function field with a centre of codimension at most one on `Y`. If the tame
symbols of a class at the codimension-one points of `Y` have finite order, then so has its tame
symbol for `V`: the valuation ring dominates the local ring of `Y` at the centre. -/
private theorem isOfFinAddOrder_tameHom_of_coheight_le_one {Y : Scheme.{u}} [IsIntegral Y]
    [IsRegular Y] (π : Y ⟶ X) [IsDominant π] [IsIso π.functionFieldMap] (t : Spec (.of V) ⟶ Y)
    (ht : ∀ a, algebraMap V X.functionField (stalkClosedPointTo (t ≫ π) a) =
      algebraMap _ X.functionField a) (hco : coheight (t (closedPoint (CommRingCat.of V))) ≤ 1)
    {c : MilnorK.degree X.functionField 2}
    (hc : ∀ (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)], coheight y = 1 →
      IsOfFinAddOrder (Y.tameHom y (MilnorK.degreeMap π.functionFieldMap.hom 2 c))) :
    IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V X.functionField c) := by
  have hφ := algebraMap_stalkClosedPointTo_of_comp π t ht
  let y : Y := t (closedPoint (CommRingCat.of V))
  by_cases h0 : coheight y = 0
  · -- The local ring at a point of codimension zero is the function field, so `V` would be a field.
    have hsurj (f : X.functionField) : ∃ v : V, algebraMap V X.functionField v = f := by
      obtain ⟨a, ha⟩ := Scheme.exists_algebraMap_stalk_eq_of_coheight_eq_zero h0
        (π.functionFieldMap f)
      refine ⟨stalkClosedPointTo t a, (hφ a).trans ?_⟩
      rw [ha, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]
    exact absurd (IsFractionRing.surjective_iff_isField.1 hsurj)
      (IsDiscreteValuationRing.not_isField V)
  · have h1 := hco.antisymm (Order.one_le_iff_ne_zero.2 h0)
    have : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
      CodimensionOnePoint.isDiscreteValuationRing_stalk ⟨y, h1⟩
    have h := TauCeti.IsDiscreteValuationRing.isOfFinAddOrder_tameHom_degreeMap
      (K := Y.functionField) (K' := X.functionField)
      (stalkClosedPointTo t).hom (inv π.functionFieldMap).hom (fun a ↦ (hφ a).symm)
      (by rw [← Scheme.tameHom_def]; exact hc y h1)
    have hid : (inv π.functionFieldMap).hom.comp π.functionFieldMap.hom = RingHom.id _ := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    rwa [MilnorK.degreeMap_degreeMap, hid, MilnorK.degreeMap_id, LinearMap.id_apply] at h

/-- **Tame symbols of finite order at all discrete valuation rings centred on a surface.** Let `X`
be a regular integral scheme of dimension at most two whose residue fields at the points of
codimension two have torsion unit groups, for instance finite residue fields. If all tame symbols of
a class at the codimension-one points of `X` have finite order, then so has its tame symbol for
every discrete valuation ring `V` of the function field with a centre on `X`, that is, such that the
generic point of `X` extends to a morphism `s : Spec V ⟶ X`. -/
theorem isOfFinAddOrder_tameHom_of_specMap_comp_eq [IsRegular X] (hX : topologicalKrullDim X ≤ 2)
    (hκ : ∀ x : X, coheight x = 2 → IsMulTorsion (X.residueField x)ˣ)
    {c : MilnorK.degree X.functionField 2}
    (hc : ∀ (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)],
      coheight x = 1 → IsOfFinAddOrder (X.tameHom x c))
    (s : Spec (.of V) ⟶ X)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ s =
      fromSpecFunctionField X) :
    IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V X.functionField c) := by
  have hs' (a : X.presheaf.stalk (s (closedPoint (CommRingCat.of V)))) :
      algebraMap V X.functionField (stalkClosedPointTo s a) = algebraMap _ X.functionField a := by
    simpa using (𝟙 X : X ⟶ X).stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq_apply
      (algebraMap V X.functionField) s (by simpa using hs) a
  let x : X := s (closedPoint (CommRingCat.of V))
  let φ : X.presheaf.stalk x →+* V := (stalkClosedPointTo s).hom
  have : IsLocalHom φ := inferInstanceAs (IsLocalHom (stalkClosedPointTo s).hom)
  have key {n : ℕ} {Y : Scheme.{u}} {T : BlowupTower X n Y}
      (hT : BlowupTower.IsRegularPointTower X T) (t : Spec (.of V) ⟶ Y) (ht : t ≫ T.toBase = s)
      (hco : coheight (t (closedPoint (CommRingCat.of V))) ≤ 1) :
      IsOfFinAddOrder (IsDiscreteValuationRing.tameHom V X.functionField c) := by
    subst ht
    have := hT.isIntegral
    have := hT.isRegular
    have := hT.isModification_toBase
    exact isOfFinAddOrder_tameHom_of_coheight_le_one T.toBase t hs' hco
      (hT.isMulTorsion_units_and_isOfFinAddOrder_tameHom hX hκ hc).2
  -- A centre of codimension at most one needs no blowup.
  by_cases hx1 : coheight x ≤ 1
  · exact key .nil s (by simp) hx1
  have hx2 : coheight x = 2 := le_antisymm
    (WithBot.coe_le_coe.1 ((coheight_le_topologicalKrullDim x).trans hX))
    (by simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.1 hx1))
  let := (ResidueField.map φ).toAlgebra
  -- If the residue field of `V` is algebraic over `κ(x)`, all its units have finite order.
  by_cases halg : Algebra.IsAlgebraic (ResidueField (X.presheaf.stalk x)) (ResidueField V)
  · rw [← ofMul_toMul (IsDiscreteValuationRing.tameHom _ _ _), isOfFinAddOrder_ofMul_iff,
      ← Units.isOfFinOrder_val]
    exact IsAlgebraic.isOfFinOrder_of_isMulTorsion_units
      (k := ResidueField (X.presheaf.stalk x)) (hκ x hx2) (halg.isAlgebraic _) (Units.ne_zero _)
  -- Otherwise the centre of `V` on some tower of blowups is not closed.
  obtain ⟨w, hw⟩ := not_forall.1 fun h ↦ halg ⟨h⟩
  obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective w
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x)
    (algebraMap V X.functionField v)
  have hb0 : algebraMap _ X.functionField b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  obtain ⟨n, Y, T, t, hT, ht, htc⟩ := s.exists_isRegularPointTower_lift_not_isClosed (V := .of V)
    (a := a) (b := b) (u := v) ((ringKrullDim_stalk_eq_coheight x).trans (congrArg _ hx2)) (by
      apply IsFractionRing.injective V X.functionField
      rw [map_mul]
      exact (hs' a).trans (((div_eq_iff hb0).1 hab).trans (congrArg _ (hs' b).symm)))
    (fun h ↦ hb0 (by rw [← hs' b]; exact (congrArg _ h).trans (map_zero _)))
    (transcendental_iff.1 hw)
  have := hT.isIntegral
  have := hT.isModification_toBase
  refine key hT t ht (Order.le_of_lt_add_one (not_le.1 fun h ↦ htc ?_))
  exact isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2)
    ((IsModification.topologicalKrullDim_le T.toBase).trans hX)
    (by rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact h)

end AlgebraicGeometry.Scheme
