/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.InvariantDifferential
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Gluing sections of the powers of `ω` over `Ell/R`

Let `R` be a commutative ring and `X = (E/S)` an object of `Ell/R`. A family of arrows `Y i ⟶ X` of
`Ell/R` whose morphisms of bases cover `S` for the fpqc topology determines the sections of
`ω_{E/S}^{⊗k}`: sections over the bases of the `Y i` whose pullbacks agree on every object over two
members of the family are the pullbacks of a unique section over `S`
(`EllObj.existsUnique_pullbackDifferentialPower_eq`). In other words, `(E/S) ↦ Γ(S, ω_{E/S}^{⊗k})`,
with pullback along the arrows of `Ell/R`, satisfies the sheaf condition for such families.

Every arrow `f : Y ⟶ X` of `Ell/R` identifies `ω_Y^{⊗k}` with the pullback of `ω_X^{⊗k}`, so on the
category over `X` the functor is the presheaf `(T, h) ↦ Γ(T, h^* ω_X^{⊗k})` on schemes over `S`,
which is an fpqc sheaf
(`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology`).

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.existsUnique_pullbackDifferentialPower_eq`: gluing.
* `TauCeti.AlgebraicGeometry.EllObj.pullbackDifferentialPower_ext`: a section is determined by its
  pullbacks to a covering family.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2 and Chapter 4.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

noncomputable section

variable {R : Type u} [CommRing R] {X Y Z : EllObj (Spec (.of R))} {k : ℕ}

/-! ### Sections over an object of `Ell/R` as sections over its base in the big site -/

-- For an arrow `f : Y ⟶ X`, sections of `f^* ω_X^{⊗k}` are sections of `ω_Y^{⊗k}`.
private abbrev bigSectionsEquiv (f : Y ⟶ X) (k : ℕ) :
    Γ((Scheme.Modules.pullback f.base).obj (X.differentialPower k), ⊤) ≃ₗ[Γ(Y.base, ⊤)]
      Γ(Y.differentialPower k, ⊤) :=
  sectionsLinearEquiv (pullbackTensorPowIsoOfIso f.base f.pullbackDifferentialLineIso k) ⊤

-- Pullback along `g : Z ⟶ Y` is restriction along `g.base` for schemes over the base of `X`.
private theorem bigSectionsEquiv_bigSectionsRestrictLE (g : Z ⟶ Y) (f : Y ⟶ X) {l : Z ⟶ X}
    (hl : g ≫ f = l)
    (s : Γ((Scheme.Modules.pullback f.base).obj (X.differentialPower k), ⊤)) :
    bigSectionsEquiv l k (bigSectionsRestrictLE (X.differentialPower k) g.base
        ((comp_base g f).symm.trans (congrArg Hom.base hl)) ⊤ ⊤ g.base.preimage_top.ge s) =
      g.pullbackDifferentialPower k (bigSectionsEquiv f k s) := by
  subst hl
  rw [sectionsLinearEquiv_apply, sectionsLinearEquiv_apply, Hom.pullbackDifferentialPower_apply,
    bigSectionsRestrictLE_apply, Hom.pullbackDifferentialLineIso_comp]
  -- the morphism of bases of `g ≫ f` is `g.base ≫ f.base` by definition
  have key : ((pullbackComp g.base f.base).hom.app (X.differentialPower k) ≫
      (pullbackCongr (rfl : g.base ≫ f.base = g.base ≫ f.base)).hom.app
        (X.differentialPower k)) ≫
      (pullbackTensorPowIsoOfIso (g.base ≫ f.base)
        (((InvertibleSheaf.pullbackComp g.base f.base).app
            X.curve.invariantDifferentialLine).symm ≪≫
          (InvertibleSheaf.pullback g.base).mapIso f.pullbackDifferentialLineIso ≪≫
            g.pullbackDifferentialLineIso) k).hom =
      (Scheme.Modules.pullback g.base).map
          (pullbackTensorPowIsoOfIso f.base f.pullbackDifferentialLineIso k).hom ≫
        (pullbackTensorPowIsoOfIso g.base g.pullbackDifferentialLineIso k).hom := by
    rw [pullbackTensorPowIsoOfIso_comp]
    simp
  exact congr($(key).app ⊤ (g.base.pullbackSectionsLE _ ⊤ ⊤ g.base.preimage_top.ge s)).trans
    (congrArg ((pullbackTensorPowIsoOfIso g.base g.pullbackDifferentialLineIso k).hom.app ⊤)
      (g.base.pullbackSectionsLE_naturality _ ⊤ ⊤ g.base.preimage_top.ge _ s))

private theorem bigSectionsEquiv_of_final (f : Y ⟶ X)
    (t : Γ((Scheme.Modules.pullback (𝟙 X.base)).obj (X.differentialPower k), ⊤)) :
    bigSectionsEquiv f k (bigSectionsRestrictLE (X.differentialPower k) f.base
        (Category.comp_id _) ⊤ ⊤ f.base.preimage_top.ge t) =
      f.pullbackDifferentialPower k
        (sectionsLinearEquiv ((pullbackId X.base).app (X.differentialPower k)) ⊤ t) := by
  rw [sectionsLinearEquiv_apply, sectionsLinearEquiv_apply, Iso.app_hom,
    Hom.pullbackDifferentialPower_apply, pullbackSectionsLE_pullbackId_hom_app]

/-! ### Gluing -/

variable {ι : Type*} {Y : ι → EllObj (Spec (.of R))} (f : ∀ i, Y i ⟶ X)
  (hf : Sieve.ofArrows (fun i ↦ (Y i).base) (fun i ↦ (f i).base) ∈ Scheme.fpqcTopology X.base)

include hf

/-- **Sections of `ω^{⊗k}` glue over `Ell/R`.** Let `f i : Y i ⟶ X` be arrows of `Ell/R` whose
morphisms of bases form an fpqc covering family, for instance a Zariski open cover. Sections of
`ω^{⊗k}` over the bases of the `Y i` whose pullbacks agree on every object over two of the `Y i` are
the pullbacks of a unique section over the base of `X`. -/
theorem existsUnique_pullbackDifferentialPower_eq (s : ∀ i, Γ((Y i).differentialPower k, ⊤))
    (hs : ∀ i j (Z : EllObj (Spec (.of R))) (g : Z ⟶ Y i) (g' : Z ⟶ Y j), g ≫ f i = g' ≫ f j →
      g.pullbackDifferentialPower k (s i) = g'.pullbackDifferentialPower k (s j)) :
    ∃! t : Γ(X.differentialPower k, ⊤), ∀ i, (f i).pullbackDifferentialPower k t = s i := by
  let F := X.differentialPower k
  -- the members of the family, as schemes over the base of `X`
  let T (i : ι) : Over X.base := Over.mk (f i).base
  let g (i : ι) : T i ⟶ Over.mk (𝟙 X.base) := Over.homMk (f i).base (Category.comp_id _)
  have hq : (X.differentialPower k).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (X.curve.invariantDifferentialLine.objTensorPow k)
  -- the sheaf condition; the restriction maps of `bigPresheaf` are `bigSectionsRestrict` by
  -- definition (`bigPresheaf_presheaf_comp_forget_map_apply`), and `rw` cannot replace them because
  -- the sections `x i` are elements of the values of the presheaf only by unfolding as well
  have hF (x : ∀ i, Γ((Scheme.Modules.pullback (T i).hom).obj F, ⊤))
      (hx : ∀ i j Z (gi : Z ⟶ T i) (gj : Z ⟶ T j), gi ≫ g i = gj ≫ g j →
        bigSectionsRestrict F gi (x i) = bigSectionsRestrict F gj (x j)) :
      ∃! t, ∀ i, bigSectionsRestrict F (g i) t = x i :=
    (Presieve.isSheafFor_arrows_iff _ _).mp
      ((isSheaf_bigPresheaf_comp_forget_fpqcTopology (S := X.base)
        (X.differentialPower k)).isSheafFor_ofArrows_over g hf) x hx
  let e := (sectionsLinearEquiv ((pullbackId X.base).app F) ⊤).toEquiv
  have he (i : ι) (t : Γ((Scheme.Modules.pullback (𝟙 X.base)).obj F, ⊤)) :
      (f i).pullbackDifferentialPower k (e t) = s i ↔
        bigSectionsRestrict F (g i) t = (bigSectionsEquiv (f i) k).symm (s i) := by
    rw [LinearEquiv.eq_symm_apply, bigSectionsRestrict_eq_bigSectionsRestrictLE]
    exact (Eq.congr_left (bigSectionsEquiv_of_final (f i) t)).symm
  refine (e.existsUnique_congr fun {t} ↦ (forall_congr' (he · t)).symm).mp
    (hF (fun i ↦ (bigSectionsEquiv (f i) k).symm (s i)) fun i j Z gi gj hg ↦ ?_)
  -- the overlap `Z` is the base of an object `W` of `Ell/R` over the two members
  obtain ⟨W, e', ki, kj, hi, hj, hk⟩ := exists_comp_eq_comp (f i) (f j) gi.left gj.left
    congr(CommaMorphism.left $hg)
  have h := hs i j W ki kj hk
  rw [← (bigSectionsEquiv (f i) k).apply_symm_apply (s i),
    ← (bigSectionsEquiv (f j) k).apply_symm_apply (s j),
    ← bigSectionsEquiv_bigSectionsRestrictLE ki (f i) hk,
    ← bigSectionsEquiv_bigSectionsRestrictLE kj (f j) rfl] at h
  replace h := congrArg (bigSectionsRestrictLE (X.differentialPower k) e'.hom (h' := Z.hom)
    (by rw [comp_base, reassoc_of% hj]; exact Over.w gj) ⊤ ⊤ e'.hom.preimage_top.ge)
    ((bigSectionsEquiv _ k).injective h)
  rw [bigSectionsRestrictLE_comp, bigSectionsRestrictLE_comp] at h
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, bigSectionsRestrict_eq_bigSectionsRestrictLE]
  exact (bigSectionsRestrictLE_congr _ hi.symm _ _ _ _ _).trans
    (h.trans (bigSectionsRestrictLE_congr _ hj _ _ _ _ _))

/-- A section of `ω^{⊗k}` is determined by its pullbacks along a family of arrows of `Ell/R` whose
morphisms of bases form an fpqc covering family. -/
theorem pullbackDifferentialPower_ext {t t' : Γ(X.differentialPower k, ⊤)}
    (h : ∀ i, (f i).pullbackDifferentialPower k t = (f i).pullbackDifferentialPower k t') :
    t = t' :=
  (existsUnique_pullbackDifferentialPower_eq f hf (fun i ↦ (f i).pullbackDifferentialPower k t')
    fun i j Z g g' hg ↦ by
      rw [← Hom.pullbackDifferentialPower_comp_apply, hg,
        Hom.pullbackDifferentialPower_comp_apply]).unique h fun _ ↦ rfl

end

end TauCeti.AlgebraicGeometry.EllObj
