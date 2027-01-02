/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Sites.Etale.DistinguishedSquare
import TauCeti.CategoryTheory.Sites.Pair
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Elementary distinguished squares on the small Nisnevich site

Let `W` be an étale `X`-scheme and `Q` an elementary distinguished square over `W`, with
`j : U ⟶ W` and `p : V ⟶ W`. The schemes `U`, `V` and `U ×_W V` are étale over `X`, so the square
is a square in the small étale site `X.Etale`
(`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.etaleSquare`). Every sheaf of sets
on the small Nisnevich site sends it to a pullback square: as on the big site
(`ElementaryDistinguishedSquare.isPullback_of_isSheaf`), this is the sheaf condition for the
covering `{j, p}` of `W`, because two morphisms to `V` with the same composite to `W` agree locally,
away from the preimage of `U`. Since the base change `U ×_W V ⟶ V` of `j` is a monomorphism, the
square is a Mayer–Vietoris square for the small Nisnevich topology
(`ElementaryDistinguishedSquare.mayerVietorisSquare`; Morel–Voevodsky, §3.1, Lemma 1.6), so
Mathlib's `GrothendieckTopology.MayerVietorisSquare` gives every abelian sheaf on the small
Nisnevich site a long exact Mayer–Vietoris sequence.

## Main declarations

* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.etaleSquare`: the square
  `U ×_W V ⟶ U, V ⟶ W` in `X.Etale`.
* `ElementaryDistinguishedSquare.ofArrows_mem_smallNisnevichTopology`: `{j, p}` covers `W` in the
  small Nisnevich topology.
* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isPullback_of_isSheaf_small`:
  a small Nisnevich sheaf of sets sends the square to a pullback square.
* `TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.mayerVietorisSquare`: the square
  as a Mayer–Vietoris square of the small Nisnevich site.

## References

* F. Morel and V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999),
  §3.1, Proposition 1.4 and Lemma 1.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (Etale.hom_ext Etale.comp_left)
open AlgebraicGeometry.Scheme.IdealSheafData
  (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff)

universe v u

namespace TauCeti.AlgebraicGeometry.Scheme

namespace ElementaryDistinguishedSquare

variable {X : AlgebraicGeometry.Scheme.{u}} {W : X.Etale}
  (Q : ElementaryDistinguishedSquare W.left)

/-- The open part `U` of an elementary distinguished square over an étale `X`-scheme `W`, as an
étale `X`-scheme. -/
noncomputable abbrev etaleU : X.Etale :=
  AlgebraicGeometry.Scheme.Etale.mk (Q.j ≫ W.hom)

/-- The étale neighbourhood `V` of an elementary distinguished square over an étale `X`-scheme
`W`, as an étale `X`-scheme. -/
noncomputable abbrev etaleV : X.Etale :=
  AlgebraicGeometry.Scheme.Etale.mk (Q.p ≫ W.hom)

/-- The fibre product `U ×_W V` of an elementary distinguished square over an étale `X`-scheme
`W`, as an étale `X`-scheme. -/
noncomputable abbrev etaleUV : X.Etale :=
  AlgebraicGeometry.Scheme.Etale.mk (Limits.pullback.snd Q.j Q.p ≫ Q.p ≫ W.hom)

/-- The open immersion `j : U ⟶ W`, as a morphism of the small étale site. -/
noncomputable abbrev etaleJ : Q.etaleU ⟶ W :=
  MorphismProperty.Over.homMk Q.j

/-- The étale morphism `p : V ⟶ W`, as a morphism of the small étale site. -/
noncomputable abbrev etaleP : Q.etaleV ⟶ W :=
  MorphismProperty.Over.homMk Q.p

/-- The projection `U ×_W V ⟶ U`, as a morphism of the small étale site. -/
noncomputable abbrev etaleFst : Q.etaleUV ⟶ Q.etaleU :=
  MorphismProperty.Over.homMk (Limits.pullback.fst Q.j Q.p)
    -- The structure morphisms of `Etale.mk` objects are their defining composites.
    (show _ ≫ Q.j ≫ W.hom = _ ≫ Q.p ≫ W.hom from Limits.pullback.condition_assoc _)

/-- The projection `U ×_W V ⟶ V`, as a morphism of the small étale site. -/
noncomputable abbrev etaleSnd : Q.etaleUV ⟶ Q.etaleV :=
  MorphismProperty.Over.homMk (Limits.pullback.snd Q.j Q.p)

@[simp] lemma etaleU_hom : Q.etaleU.hom = Q.j ≫ W.hom := (rfl)
@[simp] lemma etaleV_hom : Q.etaleV.hom = Q.p ≫ W.hom := (rfl)
@[simp] lemma etaleUV_hom : Q.etaleUV.hom = Limits.pullback.snd Q.j Q.p ≫ Q.p ≫ W.hom := (rfl)
@[simp] lemma etaleJ_left : Q.etaleJ.left = Q.j := (rfl)
@[simp] lemma etaleP_left : Q.etaleP.left = Q.p := (rfl)
@[simp] lemma etaleFst_left : Q.etaleFst.left = Limits.pullback.fst Q.j Q.p := (rfl)
@[simp] lemma etaleSnd_left : Q.etaleSnd.left = Limits.pullback.snd Q.j Q.p := (rfl)

/-- The square `U ×_W V ⟶ U, V ⟶ W` of an elementary distinguished square over `W`, in the small
étale site of `X`. -/
@[expose, simps]
noncomputable def etaleSquare : Square X.Etale where
  f₁₂ := Q.etaleFst
  f₁₃ := Q.etaleSnd
  f₂₄ := Q.etaleJ
  f₃₄ := Q.etaleP
  -- The underlying scheme morphisms of `homMk` arrows are the given ones.
  fac := Etale.hom_ext (show _ ≫ Q.j = _ ≫ Q.p from Limits.pullback.condition)

instance mono_etaleSnd : Mono Q.etaleSnd where
  right_cancellation a b h := Etale.hom_ext <|
    (cancel_mono (Limits.pullback.snd Q.j Q.p) (g := a.left) (h := b.left)).1
      (congrArg (fun f ↦ f.left) h)

instance mono_etaleJ : Mono Q.etaleJ where
  right_cancellation a b h := Etale.hom_ext <|
    (cancel_mono Q.j (g := a.left) (h := b.left)).1 (congrArg (fun f ↦ f.left) h)

instance mono_etaleSquare_f₁₃ : Mono Q.etaleSquare.f₁₃ :=
  Q.mono_etaleSnd

/-- The morphisms `j` and `p` in the small étale site, indexed by `Bool`
(`true ↦ j`, `false ↦ p`). -/
noncomputable abbrev etaleArrows :
    ∀ b : Bool, (Bool.rec Q.etaleV Q.etaleU b : X.Etale) ⟶ W :=
  Bool.rec (motive := fun b ↦ (Bool.rec Q.etaleV Q.etaleU b : X.Etale) ⟶ W) Q.etaleP Q.etaleJ

/-- `{j, p}` covers `W` in the small Nisnevich topology. -/
theorem ofArrows_mem_smallNisnevichTopology :
    Sieve.ofArrows _ Q.etaleArrows ∈ X.smallNisnevichTopology W := by
  rw [AlgebraicGeometry.Scheme.ofArrows_mem_smallNisnevichTopology_iff]
  refine ⟨fun b ↦ by cases b <;> dsimp <;> infer_instance, fun s ↦ ?_⟩
  obtain ⟨b, x, hx, hiso⟩ := Q.isNisnevichCovering.exists_isIso s
  cases b
  · exact ⟨false, x, hx, hiso⟩
  · exact ⟨true, x, hx, hiso⟩

/-- If `k₁ k₂ : T ⟶ V` have the same composite to `W`, then `T` is covered in the small Nisnevich
topology by morphisms that equalize `k₁` and `k₂` or whose composite to `W` factors through `U`. -/
private theorem equalizer_sup_pullback_mem_smallNisnevichTopology {T : X.Etale}
    (k₁ k₂ : T ⟶ Q.etaleV) (hk : k₁ ≫ Q.etaleP = k₂ ≫ Q.etaleP) :
    Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton Q.etaleJ)).pullback (k₁ ≫ Q.etaleP) ∈
      X.smallNisnevichTopology T := by
  let G := AlgebraicGeometry.Scheme.Etale.forget X
  let I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl
  have hI : (Set.range Q.j)ᶜ ⊆ Set.range I.subschemeι := fun x hx ↦
    (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ x).2 hx
  -- `G.map Q.etaleJ` and `G.map Q.etaleP` have underlying morphisms `Q.j` and `Q.p`.
  have : IsOpenImmersion (G.map Q.etaleJ).left := Q.isOpenImmersion_j
  have : Etale (G.map Q.etaleP).left := Q.etale_p
  have : IsIso (Limits.pullback.snd (G.map Q.etaleP).left I.subschemeι) := Q.isIso_pullback_snd
  refine GrothendieckTopology.superset_covering _ (fun A g hg ↦ ?_)
    (G.cover_lift X.smallNisnevichTopology (nisnevichTopology.over X)
      (AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem_over
        zariskiTopology_le_nisnevichTopology (G.map Q.etaleJ) (G.map Q.etaleP)
        I.subschemeι hI (G.map k₁) (G.map k₂) (by rw [← G.map_comp, hk, G.map_comp])))
  rw [Sieve.functorPullback_apply, Presieve.functorPullback_mem] at hg
  refine (Sieve.union_apply _).2 (((Sieve.union_apply _).1 hg).imp (fun hg ↦ ?_) fun hg ↦ ?_)
  · rw [Sieve.equalizer_apply] at hg ⊢
    exact G.map_injective (by rw [G.map_comp, G.map_comp, hg])
  · rw [Sieve.pullback_apply, Sieve.generate_apply] at hg ⊢
    obtain ⟨_, l, _, ⟨⟩, hl⟩ := hg
    exact ⟨_, G.preimage l, _, ⟨⟩, G.map_injective (by
      rw [G.map_comp, G.map_preimage, hl, G.map_comp, G.map_comp])⟩

variable {F : X.Etaleᵒᵖ ⥤ Type v}

/-- If a section `a` over `U` and a section `b` over `V` agree on `U ×_W V`, then their pullbacks
along morphisms `T ⟶ U` and `T ⟶ V` that agree over `W` are equal. -/
theorem map_eq_map_of_comp_eq {a : F.obj (op Q.etaleU)} {b : F.obj (op Q.etaleV)}
    (hab : F.map Q.etaleFst.op a = F.map Q.etaleSnd.op b) {T : X.Etale} (gu : T ⟶ Q.etaleU)
    (gv : T ⟶ Q.etaleV) (h : gu ≫ Q.etaleJ = gv ≫ Q.etaleP) :
    F.map gu.op a = F.map gv.op b := by
  have hl : gu.left ≫ Q.j = gv.left ≫ Q.p := by simpa using congrArg (fun f ↦ f.left) h
  have hv : gv.left ≫ Q.p ≫ W.hom = T.hom := MorphismProperty.Over.w gv
  have hw : Limits.pullback.lift gu.left gv.left hl ≫ Limits.pullback.snd Q.j Q.p ≫ Q.p ≫ W.hom =
      T.hom :=
    (Limits.pullback.lift_snd_assoc _ _ _ _).trans hv
  set l : T ⟶ Q.etaleUV := MorphismProperty.Over.homMk (Limits.pullback.lift gu.left gv.left hl) hw
  have h₁ : gu = l ≫ Q.etaleFst := Etale.hom_ext (Limits.pullback.lift_fst _ _ hl).symm
  have h₂ : gv = l ≫ Q.etaleSnd := Etale.hom_ext (Limits.pullback.lift_snd _ _ hl).symm
  rw [h₁, h₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hab]

variable (hF : Presieve.IsSheaf X.smallNisnevichTopology F)
include hF

/-- **Small Nisnevich sheaves on elementary distinguished squares** (Morel–Voevodsky, §3.1,
the only-if direction of Proposition 1.4): a sheaf of sets on the small Nisnevich site of `X`
sends an elementary distinguished square over an étale `X`-scheme `W` to a pullback square, so
`F(W) → F(U) ×_{F(U ×_W V)} F(V)` is bijective. -/
theorem isPullback_of_isSheaf_small :
    IsPullback (F.map Q.etaleJ.op) (F.map Q.etaleP.op) (F.map Q.etaleFst.op)
      (F.map Q.etaleSnd.op) := by
  have hW : Sieve.ofTwoArrows Q.etaleJ Q.etaleP ∈ X.smallNisnevichTopology W :=
    GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.2 (by
      rintro (_ | _)
      exacts [Sieve.ofArrows_mk _ _ WalkingPair.right, Sieve.ofArrows_mk _ _ WalkingPair.left]))
      Q.ofArrows_mem_smallNisnevichTopology
  have key (a : F.obj (op Q.etaleU)) (b : F.obj (op Q.etaleV))
      (hab : F.map Q.etaleFst.op a = F.map Q.etaleSnd.op b) :
      ∃! t : F.obj (op W), F.map Q.etaleJ.op t = a ∧ F.map Q.etaleP.op t = b :=
    hF.existsUnique_map_eq_of_ofTwoArrows_mem hW
      (fun _ ↦ Q.equalizer_sup_pullback_mem_smallNisnevichTopology) a b
      fun _ ↦ Q.map_eq_map_of_comp_eq hab
  have w : F.map Q.etaleJ.op ≫ F.map Q.etaleFst.op = F.map Q.etaleP.op ≫ F.map Q.etaleSnd.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun f ↦ F.map f.op) Q.etaleSquare.fac
  rw [Types.isPullback_iff]
  exact ⟨w, fun s t ⟨hj, hp⟩ ↦
    (key _ _ (ConcreteCategory.congr_hom w t)).unique ⟨hj, hp⟩ ⟨rfl, rfl⟩,
    fun a b hab ↦ (key a b hab).exists⟩

omit hF in
/-- **Elementary distinguished squares are Mayer–Vietoris squares** of the small Nisnevich site
(Morel–Voevodsky, §3.1, Lemma 1.6): the square `U ×_W V ⟶ U, V ⟶ W` becomes a pushout square in
sheaves of sets, so every abelian sheaf on the small Nisnevich site has a long exact
Mayer–Vietoris sequence for it. -/
@[expose, simps! toSquare]
noncomputable def mayerVietorisSquare : X.smallNisnevichTopology.MayerVietorisSquare :=
  -- `(Q.etaleSquare.op.map F.obj).IsPullback` unfolds, through the projections of
  -- `etaleSquare`, to the statement of `isPullback_of_isSheaf_small`.
  GrothendieckTopology.MayerVietorisSquare.mk' Q.etaleSquare fun F ↦
    Q.isPullback_of_isSheaf_small ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)

end ElementaryDistinguishedSquare

end TauCeti.AlgebraicGeometry.Scheme
