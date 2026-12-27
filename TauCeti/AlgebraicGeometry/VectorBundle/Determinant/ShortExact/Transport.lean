/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-!
# Comparing determinants of two extensions by the same bundle

Let `0 → C → C' → E → 0` and `0 → W → W' → E → 0` be short exact sequences of `𝒪_X`-modules with the
same third term, where `C`, `W` and `E` are finite locally free of constant rank. For an
`𝒪_X`-module `L`, an isomorphism `L ⊗ det C ≅ det W` induces an isomorphism `L ⊗ det C' ≅ det W'`:
tensor with `det E` and use the determinant comparisons
`FiniteLocallyFreeSheaf.exteriorPowerShortExactIso`. This construction commutes with isomorphisms of
`L`, and it is transitive for two-step filtrations with the same subquotients.

Since `det C` is invertible, two modules `L₁` and `L₂` with isomorphisms `L₁ ⊗ det C ≅ K` and
`L₂ ⊗ det C ≅ K` are canonically isomorphic.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.extendDeterminantIso`: the induced isomorphism,
  with its transitivity
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.extendDeterminantIso_trans`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isoOfTensorDeterminantIso`: the isomorphism
  `L₁ ≅ L₂` that intertwines two given isomorphisms.

## References

* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

section Monoidal

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] {L L₂ T K E T' K' : 𝒞}

/-- The isomorphism `L ⊗ T' ≅ L ⊗ T ⊗ E ≅ K ⊗ E ≅ K'`. -/
private def extendIso (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K') (e : L ⊗ T ≅ K) : L ⊗ T' ≅ K' :=
  whiskerLeftIso L γ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e E ≪≫ κ

private theorem whiskerLeft_comp_extendIso_hom (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K')
    (e : L ⊗ T ≅ K) :
    L ◁ γ.hom ≫ (extendIso γ κ e).hom = (α_ _ _ _).inv ≫ e.hom ▷ E ≫ κ.hom := by
  simp [extendIso]

private theorem extendIso_whiskerRightIso (γ : T ⊗ E ≅ T') (κ : K ⊗ E ≅ K') (θ : L ≅ L₂)
    (e : L₂ ⊗ T ≅ K) :
    extendIso γ κ (whiskerRightIso θ T ≪≫ e) = whiskerRightIso θ T' ≪≫ extendIso γ κ e := by
  ext1
  simp [extendIso, ← whisker_exchange_assoc]

private theorem extendIso_trans {P Q G T₁ T₂ K₁ K₂ : 𝒞} {γ₁ : T ⊗ P ≅ T₁} {γ₂ : T₁ ⊗ Q ≅ T₂}
    {γ₃ : T ⊗ G ≅ T₂} {κ₁ : K ⊗ P ≅ K₁} {κ₂ : K₁ ⊗ Q ≅ K₂} {κ₃ : K ⊗ G ≅ K₂} {g : P ⊗ Q ≅ G}
    (hγ : γ₁.hom ▷ Q ≫ γ₂.hom = (α_ _ _ _).hom ≫ T ◁ g.hom ≫ γ₃.hom)
    (hκ : κ₁.hom ▷ Q ≫ κ₂.hom = (α_ _ _ _).hom ≫ K ◁ g.hom ≫ κ₃.hom) (e : L ⊗ T ≅ K) :
    extendIso γ₂ κ₂ (extendIso γ₁ κ₁ e) = extendIso γ₃ κ₃ e := by
  have h₁ := congrArg (fun f ↦ f ▷ Q) (whiskerLeft_comp_extendIso_hom γ₁ κ₁ e)
  ext1
  -- Compare after the isomorphism `L ⊗ (T ⊗ P) ⊗ Q ≅ L ⊗ T₂`.
  rw [← cancel_epi (L ◁ (γ₁.hom ▷ Q ≫ γ₂.hom)),
    ← cancel_epi (α_ L (T ⊗ P) Q).hom]
  conv_rhs => rw [hγ, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    whiskerLeft_comp_extendIso_hom]
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp_extendIso_hom]
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc] at h₁
  rw [reassoc_of% h₁, hκ, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

end Monoidal

noncomputable section

variable {X : Scheme.{u}}

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

section Iso

variable {n r m : ℕ} {E : FixedRank X n} {G : FixedRank X r} {M : X.Modules}
  {f : E.obj.obj ⟶ M} {g : M ⟶ G.obj.obj} {hz : f ≫ g = 0}

/-- The determinant comparison `⋀ⁿ E ⊗ ⋀ʳ G ≅ ⋀ᵐ M` of an extension `0 → E → M → G → 0`, for a
natural number `m` equal to `n + r`. -/
def exteriorPowerShortExactIsoOfEq (h : (ShortComplex.mk f g hz).ShortExact) (hm : n + r = m) :
    D[n,E.obj.obj] ⊗ D[r,G.obj.obj] ≅ D[m,M] :=
  exteriorPowerShortExactIso h ≪≫ eqToIso (congrArg (fun k ↦ D[k,M]) hm)

/-- For `m = n + r`, the comparison `exteriorPowerShortExactIsoOfEq` is
`exteriorPowerShortExactIso`. -/
@[simp]
theorem exteriorPowerShortExactIsoOfEq_rfl (h : (ShortComplex.mk f g hz).ShortExact) :
    exteriorPowerShortExactIsoOfEq h rfl = exteriorPowerShortExactIso h := by
  simp [exteriorPowerShortExactIsoOfEq]

end Iso

section Push

variable {c n r c' n' : ℕ} {C : FixedRank X c} {W : FixedRank X n} {E : FixedRank X r}
  {C' W' L : X.Modules}
  {a : C.obj.obj ⟶ C'} {b : C' ⟶ E.obj.obj} {hab : a ≫ b = 0}
  {s : W.obj.obj ⟶ W'} {t : W' ⟶ E.obj.obj} {hst : s ≫ t = 0}

/-- Let `0 → C → C' → E → 0` and `0 → W → W' → E → 0` be extensions by the same bundle `E`. An
isomorphism `L ⊗ det C ≅ det W` induces an isomorphism `L ⊗ det C' ≅ det W'`: tensor with `det E`
and use the determinants of the extensions. -/
def extendDeterminantIso (hC : (ShortComplex.mk a b hab).ShortExact)
    (hW : (ShortComplex.mk s t hst).ShortExact) (hc : c + r = c') (hn : n + r = n')
    (e : L ⊗ D[c,C.obj.obj] ≅ D[n,W.obj.obj]) : L ⊗ D[c',C'] ≅ D[n',W'] :=
  extendIso (exteriorPowerShortExactIsoOfEq hC hc) (exteriorPowerShortExactIsoOfEq hW hn) e

/-- The defining square of `extendDeterminantIso`. -/
@[reassoc]
theorem whiskerLeft_comp_extendDeterminantIso_hom (hC : (ShortComplex.mk a b hab).ShortExact)
    (hW : (ShortComplex.mk s t hst).ShortExact) (hc : c + r = c') (hn : n + r = n')
    (e : L ⊗ D[c,C.obj.obj] ≅ D[n,W.obj.obj]) :
    L ◁ (exteriorPowerShortExactIsoOfEq hC hc).hom ≫ (extendDeterminantIso hC hW hc hn e).hom =
      (α_ _ _ _).inv ≫ e.hom ▷ D[r,E.obj.obj] ≫ (exteriorPowerShortExactIsoOfEq hW hn).hom :=
  whiskerLeft_comp_extendIso_hom _ _ e

/-- `extendDeterminantIso` commutes with changing the line `L` by an isomorphism. -/
theorem extendDeterminantIso_whiskerRightIso {L₂ : X.Modules}
    (hC : (ShortComplex.mk a b hab).ShortExact) (hW : (ShortComplex.mk s t hst).ShortExact)
    (hc : c + r = c') (hn : n + r = n') (θ : L ≅ L₂) (e : L₂ ⊗ D[c,C.obj.obj] ≅ D[n,W.obj.obj]) :
    extendDeterminantIso hC hW hc hn (whiskerRightIso θ _ ≪≫ e) =
      whiskerRightIso θ _ ≪≫ extendDeterminantIso hC hW hc hn e :=
  extendIso_whiskerRightIso _ _ θ e

end Push

section Tower

variable {c n p q r c₁ n₁ c₂ n₂ : ℕ} {C : FixedRank X c} {W : FixedRank X n} {C₁ : FixedRank X c₁}
  {W₁ : FixedRank X n₁} {C₂ W₂ L : X.Modules} {P : FixedRank X p} {Q : FixedRank X q}
  {G : FixedRank X r} {π₁ : P.obj.obj ⟶ G.obj.obj} {π₂ : G.obj.obj ⟶ Q.obj.obj} {hπ : π₁ ≫ π₂ = 0}
  {a₁ : C.obj.obj ⟶ C₁.obj.obj} {b₁ : C₁.obj.obj ⟶ P.obj.obj} {hab₁ : a₁ ≫ b₁ = 0}
  {a₂ : C₁.obj.obj ⟶ C₂} {b₂ : C₂ ⟶ Q.obj.obj} {hab₂ : a₂ ≫ b₂ = 0}
  {a₃ : C.obj.obj ⟶ C₂} {b₃ : C₂ ⟶ G.obj.obj} {hab₃ : a₃ ≫ b₃ = 0}
  {s₁ : W.obj.obj ⟶ W₁.obj.obj} {t₁ : W₁.obj.obj ⟶ P.obj.obj} {hst₁ : s₁ ≫ t₁ = 0}
  {s₂ : W₁.obj.obj ⟶ W₂} {t₂ : W₂ ⟶ Q.obj.obj} {hst₂ : s₂ ≫ t₂ = 0}
  {s₃ : W.obj.obj ⟶ W₂} {t₃ : W₂ ⟶ G.obj.obj} {hst₃ : s₃ ≫ t₃ = 0}

/-- The associativity of the determinant comparison of a filtration, with the ranks as separate
natural numbers. -/
private theorem associativity_ofEq (hC₁ : (ShortComplex.mk a₁ b₁ hab₁).ShortExact)
    (hC₂ : (ShortComplex.mk a₂ b₂ hab₂).ShortExact) (hC₃ : (ShortComplex.mk a₃ b₃ hab₃).ShortExact)
    (hG : (ShortComplex.mk π₁ π₂ hπ).ShortExact) (hr : p + q = r) (h₁ : c + p = c₁)
    (h₂ : c₁ + q = c₂) (h₃ : c + r = c₂) (ha : a₁ ≫ a₂ = a₃) (hb : b₃ ≫ π₂ = b₂)
    (hab : a₂ ≫ b₃ = b₁ ≫ π₁) :
    (exteriorPowerShortExactIsoOfEq hC₁ h₁).hom ▷ D[q,Q.obj.obj] ≫
        (exteriorPowerShortExactIsoOfEq hC₂ h₂).hom =
      (α_ _ _ _).hom ≫ D[c,C.obj.obj] ◁ (exteriorPowerShortExactIsoOfEq hG hr).hom ≫
        (exteriorPowerShortExactIsoOfEq hC₃ h₃).hom := by
  subst hr h₁ h₂
  have h := exteriorPowerShortExactIso_associativity hC₁ hC₂ hG hC₃ ha hb hab
  simpa [exteriorPowerShortExactIsoOfEq] using h

/-- **Transitivity of `extendDeterminantIso`.** For filtrations `C ⊆ C₁ ⊆ C₂` and `W ⊆ W₁ ⊆ W₂` with
the same subquotients `P`, `Q` and the same total quotient `G`, extending an isomorphism
`L ⊗ det C ≅ det W` in two steps agrees with extending it in one step. -/
theorem extendDeterminantIso_trans (hC₁ : (ShortComplex.mk a₁ b₁ hab₁).ShortExact)
    (hC₂ : (ShortComplex.mk a₂ b₂ hab₂).ShortExact) (hC₃ : (ShortComplex.mk a₃ b₃ hab₃).ShortExact)
    (hW₁ : (ShortComplex.mk s₁ t₁ hst₁).ShortExact)
    (hW₂ : (ShortComplex.mk s₂ t₂ hst₂).ShortExact) (hW₃ : (ShortComplex.mk s₃ t₃ hst₃).ShortExact)
    (hG : (ShortComplex.mk π₁ π₂ hπ).ShortExact) (hr : p + q = r)
    (hc₁ : c + p = c₁) (hc₂ : c₁ + q = c₂) (hc₃ : c + r = c₂)
    (hn₁ : n + p = n₁) (hn₂ : n₁ + q = n₂) (hn₃ : n + r = n₂)
    (ha : a₁ ≫ a₂ = a₃) (hb : b₃ ≫ π₂ = b₂) (hab : a₂ ≫ b₃ = b₁ ≫ π₁)
    (hs : s₁ ≫ s₂ = s₃) (ht : t₃ ≫ π₂ = t₂) (hst : s₂ ≫ t₃ = t₁ ≫ π₁)
    (e : L ⊗ D[c,C.obj.obj] ≅ D[n,W.obj.obj]) :
    extendDeterminantIso hC₂ hW₂ hc₂ hn₂ (extendDeterminantIso hC₁ hW₁ hc₁ hn₁ e) =
      extendDeterminantIso hC₃ hW₃ hc₃ hn₃ e :=
  extendIso_trans (associativity_ofEq hC₁ hC₂ hC₃ hG hr hc₁ hc₂ hc₃ ha hb hab)
    (associativity_ofEq hW₁ hW₂ hW₃ hG hr hn₁ hn₂ hn₃ hs ht hst) e

end Tower

section Compare

variable {n : ℕ} {C : FixedRank X n} {K L₁ L₂ L₃ : X.Modules}

variable (C) in
/-- Tensoring on the right with the determinant of a vector bundle is an equivalence. -/
private theorem isEquivalence_tensorRight_exteriorPower :
    (tensorRight D[n,C.obj.obj]).IsEquivalence := by
  have h : (tensorRight ((determinant X n).obj C).obj).IsEquivalence := inferInstance
  rwa [determinant_obj_obj] at h

/-- Modules `L₁` and `L₂` with isomorphisms `L₁ ⊗ det C ≅ K` and `L₂ ⊗ det C ≅ K`, for a vector
bundle `C`, are isomorphic: the isomorphism is the one that intertwines the two given ones. -/
def isoOfTensorDeterminantIso (e₁ : L₁ ⊗ D[n,C.obj.obj] ≅ K) (e₂ : L₂ ⊗ D[n,C.obj.obj] ≅ K) :
    L₁ ≅ L₂ :=
  haveI := isEquivalence_tensorRight_exteriorPower C
  (tensorRight D[n,C.obj.obj]).preimageIso (e₁ ≪≫ e₂.symm)

/-- `isoOfTensorDeterminantIso` intertwines the two given isomorphisms. -/
@[simp]
theorem whiskerRightIso_isoOfTensorDeterminantIso (e₁ : L₁ ⊗ D[n,C.obj.obj] ≅ K)
    (e₂ : L₂ ⊗ D[n,C.obj.obj] ≅ K) :
    whiskerRightIso (isoOfTensorDeterminantIso e₁ e₂) D[n,C.obj.obj] ≪≫ e₂ = e₁ := by
  have := isEquivalence_tensorRight_exteriorPower C
  have h : (isoOfTensorDeterminantIso e₁ e₂).hom ▷ D[n,C.obj.obj] = e₁.hom ≫ e₂.inv :=
    (tensorRight D[n,C.obj.obj]).map_preimage _
  ext1
  rw [Iso.trans_hom, whiskerRightIso_hom, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `isoOfTensorDeterminantIso` is the only isomorphism that intertwines the two given ones. -/
theorem eq_isoOfTensorDeterminantIso {e₁ : L₁ ⊗ D[n,C.obj.obj] ≅ K} {e₂ : L₂ ⊗ D[n,C.obj.obj] ≅ K}
    {θ : L₁ ≅ L₂} (h : whiskerRightIso θ D[n,C.obj.obj] ≪≫ e₂ = e₁) :
    θ = isoOfTensorDeterminantIso e₁ e₂ := by
  have := isEquivalence_tensorRight_exteriorPower C
  have h' := h.trans (whiskerRightIso_isoOfTensorDeterminantIso e₁ e₂).symm
  ext1
  refine (tensorRight D[n,C.obj.obj]).map_injective ?_
  exact (cancel_mono e₂.hom).mp (congrArg Iso.hom h')

/-- The comparisons of three modules compose. -/
theorem isoOfTensorDeterminantIso_trans (e₁ : L₁ ⊗ D[n,C.obj.obj] ≅ K)
    (e₂ : L₂ ⊗ D[n,C.obj.obj] ≅ K) (e₃ : L₃ ⊗ D[n,C.obj.obj] ≅ K) :
    isoOfTensorDeterminantIso e₁ e₂ ≪≫ isoOfTensorDeterminantIso e₂ e₃ =
      isoOfTensorDeterminantIso e₁ e₃ := by
  refine eq_isoOfTensorDeterminantIso ?_
  have h₁ := whiskerRightIso_isoOfTensorDeterminantIso e₁ e₂
  have h₂ := whiskerRightIso_isoOfTensorDeterminantIso e₂ e₃
  conv_rhs => rw [← h₁, ← h₂]
  ext1
  simp

end Compare

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
