/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.AlgebraicGeometry.Modules.Restriction.Lifting

/-!
# Local lifting and local derived maps from strictly perfect complexes

A strictly perfect complex `P` of `𝒪_X`-modules behaves locally on `X` like a bounded complex of
projectives: every morphism from a finite locally free sheaf lifts locally across an epimorphism
(`exists_restrict_lift_of_epi`), and consequently every chain map from `P` into a complex exact
in degrees `≥ a` (where `P^i = 0` for `i < a`) is locally nullhomotopic
(`exists_restrict_homotopy_zero`).

Applying this to mapping cones yields the two fundamental local lifting results for strictly
perfect complexes:

* **Local lifting of chain maps** (Stacks Tag 08C8): if `P` is strictly perfect with `P^i = 0` for
  `i < a` and `φ : M ⟶ N` induces epimorphisms on `H^j` and monomorphisms on `H^{j+1}` for all
  `j ≥ a` (in particular, an epimorphism on `H^a` and isomorphisms on `H^j` for `j > a`, or a
  quasi-isomorphism), then every chain map `α : P ⟶ N` lifts locally on `X` to a chain map
  `β : P|_U ⟶ M|_U` such that `β ≫ φ|_U` is chain homotopic to `α|_U`
  (`exists_restrict_lift_homotopy_of_epi_mono`, `exists_restrict_lift_homotopy`,
  `exists_restrict_lift_homotopy_of_quasiIso`).
* **Local representatives and uniqueness of derived maps** (Stacks Tag 08C9): any two chain maps
  `f₁, f₂ : P ⟶ M` with equal image in `D(X.Modules)` are locally chain homotopic
  (`exists_restrict_homotopy_of_Q_map_eq`), and every derived morphism
  `DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M` is locally represented by an actual chain map
  `P|_U ⟶ M|_U` (`exists_restrict_mapDerivedCategory_eq`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_restrict_homotopy_zero` and
  `AlgebraicGeometry.Scheme.Modules.exists_restrict_homotopy_zero_of_acyclic`: local nullhomotopy
  of chain maps from strictly perfect complexes into complexes exact in degrees `≥ a`, where the
  source vanishes below `a`, or acyclic complexes;
* `AlgebraicGeometry.Scheme.Modules.exists_restrict_lift_homotopy_of_epi_mono`,
  `AlgebraicGeometry.Scheme.Modules.exists_restrict_lift_homotopy`, and
  `AlgebraicGeometry.Scheme.Modules.exists_restrict_lift_homotopy_of_quasiIso`: local lifting of
  chain maps up to homotopy (Stacks Tag 08C8);
* `AlgebraicGeometry.Scheme.Modules.exists_restrict_homotopy_of_Q_map_eq` and
  `AlgebraicGeometry.Scheme.Modules.exists_restrict_mapDerivedCategory_eq`: local homotopy
  uniqueness and local chain representatives for derived morphisms out of strictly perfect
  complexes (Stacks Tag 08C9).

## References

* [The Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8)
* [The Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
-/

public section

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe v v' u

noncomputable section

section HelperRestriction

/-- Transport a local nullhomotopy from an open `W` of an open subscheme `V` back to an open of
`X`. -/
private lemma exists_restrict_homotopy_zero_of_open {X : Scheme.{u}} {V : X.Opens}
    {W : V.toScheme.Opens} {x : X} (hxV : x ∈ V) (hxW : (⟨x, hxV⟩ : V.toScheme) ∈ W)
    {P K : CochainComplex X.Modules ℤ} {f : P ⟶ K}
    (H : Homotopy (((restrictFunctor W.ι).mapHomologicalComplex (.up ℤ)).map
      (((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).map f)) 0) :
    ∃ (U : X.Opens), x ∈ U ∧
      Nonempty (Homotopy (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) 0) := by
  let U := (W.ι ≫ V.ι).opensRange
  have hxU : x ∈ U := Scheme.Hom.mem_opensRange.mpr ⟨⟨⟨x, hxV⟩, hxW⟩, rfl⟩
  let G := restrictFunctor V.ι ⋙ restrictFunctor W.ι ⋙
    restrictFunctor (W.ι ≫ V.ι).isoOpensRange.inv
  have H' : Homotopy ((G.mapHomologicalComplex (.up ℤ)).map f)
      ((G.mapHomologicalComplex (.up ℤ)).map 0) :=
    ((restrictFunctor (W.ι ≫ V.ι).isoOpensRange.inv).mapHomotopy H).trans
      (Homotopy.ofEq (by simp))
  exact ⟨U, hxU, ⟨(Homotopy.ofNatIso (restrictOpensRangeIso V W) H').trans
    (Homotopy.ofEq (by simp))⟩⟩

end HelperRestriction

section LocalNullhomotopy

/-- On an open neighbourhood `V` of `x`, subtract a one-degree homotopy from `f : P ⟶ K` to
obtain a chain map `f'` vanishing in the top degree `b` of `P`. -/
private lemma exists_restrict_sub_top_eq_zero {X : Scheme.{u}} {P K : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) (b : ℤ) [P.IsStrictlyLE b] (hKb : K.ExactAt b) (f : P ⟶ K)
    (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧
      ∃ (f' : ((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).obj K),
      f'.f b = 0 ∧
        Nonempty (Homotopy (((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).map f) f') := by
  let S := K.sc' (b - 1) b (b + 1)
  have hS : S.Exact :=
    (K.exactAt_iff' (b - 1) b (b + 1) (by simp) (by simp)).mp hKb
  have : Epi S.toCycles := hS.epi_toCycles
  have hfb : f.f b ≫ S.g = 0 := by
    simp only [S, shortComplexFunctor'_obj_g]
    rw [f.comm b (b + 1),
      (P.isZero_of_isStrictlyLE b (b + 1) (by omega)).eq_of_tgt (P.d b (b + 1)) 0, zero_comp]
  let g : P.X b ⟶ S.cycles := S.liftCycles (f.f b) hfb
  obtain ⟨V, hxV, s, hs⟩ :=
    exists_restrict_lift_of_epi (((isStrictlyPerfect_iff P).mp hP).2 b) S.toCycles g x
  let RV := (restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)
  let PV : CochainComplex V.toScheme.Modules ℤ := RV.obj P
  let KV : CochainComplex V.toScheme.Modules ℤ := RV.obj K
  let fV : PV ⟶ KV := RV.map f
  let s' : PV.X b ⟶ KV.X (b - 1) := s
  have hs' : s' ≫ KV.d (b - 1) b = fV.f b := by
    have hcomp := congr_arg (· ≫ (restrictFunctor V.ι).map S.iCycles) hs
    simp only [g, Category.assoc, ← Functor.map_comp, ShortComplex.toCycles_i,
      ShortComplex.liftCycles_i] at hcomp
    exact hcomp
  let homTop : ∀ i j : ℤ, PV.X i ⟶ KV.X j := fun i j ↦
    if h : i = b ∧ j = b - 1 then
      (PV.XIsoOfEq h.1).hom ≫ s' ≫ (KV.XIsoOfEq h.2).inv
    else 0
  have hzeroTop : ∀ i j : ℤ, ¬(ComplexShape.up ℤ).Rel j i → homTop i j = 0 := by
    intro i j hij
    dsimp only [homTop]
    rw [dite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hij (by simp)
  let Htop : Homotopy (Homotopy.nullHomotopicMap homTop) 0 :=
    Homotopy.nullHomotopy homTop hzeroTop
  let f' : PV ⟶ KV := fV - Homotopy.nullHomotopicMap homTop
  have hf'_b : f'.f b = 0 := by
    rw [HomologicalComplex.sub_f_apply,
      Homotopy.nullHomotopicMap_f (k₂ := b - 1) (k₁ := b) (k₀ := b + 1) (by simp) (by simp)]
    have hnext : homTop (b + 1) b = 0 := by simp [homTop]
    have hprev : homTop b (b - 1) = s' := by simp [homTop]
    rw [hnext, hprev, comp_zero, zero_add, hs', sub_self]
  have H : Homotopy fV f' :=
    (Homotopy.ofEq (sub_add_cancel fV (Homotopy.nullHomotopicMap homTop)).symm).trans
      (((Homotopy.refl f').add Htop).trans (Homotopy.ofEq (add_zero f')))
  exact ⟨V, hxV, f', hf'_b, ⟨H⟩⟩

/-- Induction core for `exists_restrict_homotopy_zero`, inducting on the width `n` of
`[a, a + n]`. -/
private lemma exists_restrict_homotopy_zero_aux :
    ∀ (n : ℕ) {X : Scheme.{u}} {P K : CochainComplex X.Modules ℤ}
      (_hP : isStrictlyPerfect X P) (a : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE (a + n)]
      (_hK : ∀ j ≥ a, K.ExactAt j) (f : P ⟶ K) (x : X),
      ∃ (U : X.Opens), x ∈ U ∧
        Nonempty (Homotopy (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) 0)
  | n, X, P, K, hP, a, hge, hle, hK, f, x => by
    let b : ℤ := a + n
    obtain ⟨V, hxV, f', hf'_b, ⟨Hstep⟩⟩ :=
      exists_restrict_sub_top_eq_zero hP b (hK b (by omega)) f x
    let RV := (restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)
    let PV : CochainComplex V.toScheme.Modules ℤ := RV.obj P
    let KV : CochainComplex V.toScheme.Modules ℤ := RV.obj K
    let fV : PV ⟶ KV := RV.map f
    have : PV.IsStrictlyGE a := inferInstance
    have : PV.IsStrictlyLE b := inferInstance
    cases n with
    | zero =>
      -- When `n = 0`, `b = a`, so `f'` vanishes in every degree and `Hstep` kills `fV`.
      have hf'_zero : f' = 0 := by
        refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
        rcases lt_trichotomy i b with hlt | rfl | hgt
        · exact (PV.isZero_of_isStrictlyGE a i (by omega)).eq_of_src _ _
        · exact hf'_b
        · exact (PV.isZero_of_isStrictlyLE b i hgt).eq_of_src _ _
      exact ⟨V, hxV, ⟨Hstep.trans (Homotopy.ofEq hf'_zero)⟩⟩
    | succ m =>
      -- Factor `f'` through the brutal truncation `PV^{≤ a + m}` and apply the IH.
      have hf'_gt : ∀ i : ℤ, a + m < i → f'.f i = 0 := by
        intro i hi
        by_cases hib : i = b
        · exact hib ▸ hf'_b
        · exact (PV.isZero_of_isStrictlyLE b i (by omega)).eq_of_src _ _
      let QV : CochainComplex V.toScheme.Modules ℤ :=
        PV.stupidTrunc (ComplexShape.embeddingUpIntLE (a + m))
      let π : PV ⟶ QV := PV.πStupidTrunc (ComplexShape.embeddingUpIntLE (a + m))
      let fTrunc : QV ⟶ KV := PV.descStupidTruncLE (a + m) f' hf'_gt
      have hπf : π ≫ fTrunc = f' :=
        PV.πStupidTruncLE_comp_descStupidTruncLE (a + m) f' hf'_gt
      have hQV_perf : isStrictlyPerfect V.toScheme QV :=
        isStrictlyPerfect_stupidTrunc_embeddingUpIntLE
          (isStrictlyPerfect_restrict V.ι hP) (a + m)
      have : QV.IsStrictlyGE a := inferInstance
      have : QV.IsStrictlyLE (a + m) := inferInstance
      have hKV_exact : ∀ j ≥ a, KV.ExactAt j := fun j hj ↦ (hK j hj).map (restrictFunctor V.ι)
      obtain ⟨W, hxW, ⟨Htrunc⟩⟩ := exists_restrict_homotopy_zero_aux m hQV_perf a hKV_exact
        fTrunc (⟨x, hxV⟩ : V.toScheme)
      let RW := (restrictFunctor W.ι).mapHomologicalComplex (.up ℤ)
      have H' : Homotopy (RW.map f') 0 :=
        (Homotopy.ofEq (by rw [← hπf, Functor.map_comp])).trans
          ((Htrunc.compLeft (RW.map π)).trans (Homotopy.ofEq comp_zero))
      have HfVW : Homotopy (RW.map fV) 0 :=
        ((restrictFunctor W.ι).mapHomotopy Hstep).trans H'
      exact exists_restrict_homotopy_zero_of_open hxV hxW HfVW

/-- Every chain map from a strictly perfect complex `P` with `P^i = 0` for `i < a` into a complex
`K` exact in degrees `≥ a` is locally nullhomotopic on `X`. -/
theorem exists_restrict_homotopy_zero {X : Scheme.{u}} {P K : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) (a : ℤ) [P.IsStrictlyGE a]
    (hK : ∀ j ≥ a, K.ExactAt j) (f : P ⟶ K) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧
      Nonempty (Homotopy (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) 0) := by
  obtain ⟨⟨_, b', _, hb'⟩, _⟩ := (isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE P).mp hP
  let b : ℤ := max a b'
  let n : ℕ := (b - a).toNat
  have hbn : a + n = b := by omega
  have : P.IsStrictlyLE (a + n) :=
    (CochainComplex.isStrictlyLE_iff P (a + n)).mpr fun i hi ↦
      P.isZero_of_isStrictlyLE b' i (by omega)
  exact exists_restrict_homotopy_zero_aux n hP a hK f x

/-- Every chain map from a strictly perfect complex into an acyclic complex is locally
nullhomotopic on `X`. -/
theorem exists_restrict_homotopy_zero_of_acyclic {X : Scheme.{u}} {P K : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) (hK : K.Acyclic) (f : P ⟶ K) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧
      Nonempty (Homotopy (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) 0) := by
  obtain ⟨⟨a, _, ha, _⟩, _⟩ := (isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE P).mp hP
  exact exists_restrict_homotopy_zero hP a (fun j _ ↦ hK j) f x

end LocalNullhomotopy

section LocalLifting

/-- **Local lifting of chain maps under an epi/mono hypothesis**: if `P` is strictly perfect with
`P^i = 0` for `i < a` and `φ : M ⟶ N` induces epimorphisms on `H^j` and monomorphisms on `H^{j+1}`
for every `j ≥ a`, then every chain map `α : P ⟶ N` lifts locally on `X` to a chain map
`β : P|_U ⟶ M|_U` such that `β ≫ φ|_U` is chain homotopic to `α|_U`. -/
theorem exists_restrict_lift_homotopy_of_epi_mono {X : Scheme.{u}}
    {P M N : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) (a : ℤ) [P.IsStrictlyGE a]
    (φ : M ⟶ N)
    (hφ : ∀ j ≥ a, Epi (HomologicalComplex.homologyMap φ j) ∧
      Mono (HomologicalComplex.homologyMap φ (j + 1)))
    (α : P ⟶ N) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (β : ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj M),
      Nonempty (Homotopy (β ≫ ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map φ)
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map α)) := by
  have hcone : ∀ j ≥ a, (CochainComplex.mappingCone φ).ExactAt j := fun j hj ↦
    (CochainComplex.exactAt_mappingCone_iff φ j).mpr (hφ j hj)
  obtain ⟨U, hxU, ⟨H⟩⟩ := exists_restrict_homotopy_zero hP a hcone
    (α ≫ CochainComplex.mappingCone.inr φ) x
  let RU := (restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)
  have H' : Homotopy (RU.map α ≫ CochainComplex.mappingCone.inr (RU.map φ)) 0 := by
    have hcomp : RU.map α ≫ CochainComplex.mappingCone.inr (RU.map φ) =
        RU.map (α ≫ CochainComplex.mappingCone.inr φ) ≫
          (CochainComplex.mappingCone.mapHomologicalComplexIso φ (restrictFunctor U.ι)).hom := by
      rw [Functor.map_comp, Category.assoc, CochainComplex.mappingCone.map_inr]
    exact (Homotopy.ofEq hcomp).trans ((H.compRight _).trans (Homotopy.ofEq (zero_comp)))
  obtain ⟨β, hβ⟩ := CochainComplex.mappingCone.exists_lift_homotopy_of_homotopy_comp_inr H'
  exact ⟨U, hxU, β, hβ⟩

/-- **Local lifting of chain maps** (Stacks Tag 08C8): if `P` is strictly perfect with `P^i = 0`
for `i < a` and `φ : M ⟶ N` induces an epimorphism on `H^a` and isomorphisms on `H^j` for all
`j > a`, then every chain map `α : P ⟶ N` lifts locally on `X` to a chain map `β : P|_U ⟶ M|_U`
such that `β ≫ φ|_U` is chain homotopic to `α|_U`. -/
theorem exists_restrict_lift_homotopy {X : Scheme.{u}}
    {P M N : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) (a : ℤ) [P.IsStrictlyGE a]
    (φ : M ⟶ N)
    (hφ_epi : Epi (HomologicalComplex.homologyMap φ a))
    (hφ_iso : ∀ j > a, IsIso (HomologicalComplex.homologyMap φ j))
    (α : P ⟶ N) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (β : ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj M),
      Nonempty (Homotopy (β ≫ ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map φ)
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map α)) := by
  refine exists_restrict_lift_homotopy_of_epi_mono hP a φ (fun j hj ↦ ?_) α x
  have : IsIso (HomologicalComplex.homologyMap φ (j + 1)) := hφ_iso (j + 1) (by omega)
  refine ⟨?_, inferInstance⟩
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hφ_epi
  · have := hφ_iso j hlt
    infer_instance

/-- Every chain map from a strictly perfect complex lifts locally up to homotopy across any
quasi-isomorphism. -/
theorem exists_restrict_lift_homotopy_of_quasiIso {X : Scheme.{u}}
    {P M N : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P)
    (φ : M ⟶ N) [QuasiIso φ] (α : P ⟶ N) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (β : ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj M),
      Nonempty (Homotopy (β ≫ ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map φ)
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map α)) := by
  obtain ⟨⟨a, _, ha, _⟩, _⟩ := (isStrictlyPerfect_iff_exists_isStrictlyGE_isStrictlyLE P).mp hP
  exact exists_restrict_lift_homotopy hP a φ inferInstance (fun _ _ ↦ inferInstance) α x

end LocalLifting

section LocalDerivedMaps

/-- **Local homotopy uniqueness** (Stacks Tag 08C9, first half): if two chain maps
`f₁, f₂ : P ⟶ M` from a strictly perfect complex `P` have the same image in `D(X.Modules)`, then
they are locally chain homotopic on `X`. -/
theorem exists_restrict_homotopy_of_Q_map_eq {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {P M : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) (f₁ f₂ : P ⟶ M)
    (hf : DerivedCategory.Q.map f₁ = DerivedCategory.Q.map f₂) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧
      Nonempty (Homotopy
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f₁)
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f₂)) := by
  -- Pass to `HomotopyCategory` and use the left calculus of fractions for `DerivedCategory.Qh`.
  let K := HomotopyCategory.quotient X.Modules (.up ℤ)
  have hQh : DerivedCategory.Qh.map (K.map (f₁ - f₂)) = 0 := by
    have hnat := (DerivedCategory.quotientCompQhIso X.Modules).hom.naturality (f₁ - f₂)
    have hQ0 : DerivedCategory.Q.map (f₁ - f₂) = 0 := by
      rw [Functor.map_sub, hf, sub_self]
    simp only [Functor.comp_map, hQ0] at hnat
    exact (cancel_mono ((DerivedCategory.quotientCompQhIso X.Modules).hom.app M)).mp
      (hnat.trans (by simp))
  rw [← DerivedCategory.Qh.map_zero] at hQh
  obtain ⟨M'h, sh, hsh, hfac⟩ := (MorphismProperty.map_eq_iff_postcomp DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (.up ℤ)) (K.map (f₁ - f₂)) 0).mp hQh
  obtain ⟨M', rfl⟩ := HomotopyCategory.quotient_obj_surjective M'h
  obtain ⟨s, rfl⟩ := K.map_surjective sh
  have : QuasiIso s := by
    rwa [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff]
  have H : Homotopy ((f₁ - f₂) ≫ s) 0 := HomotopyCategory.homotopyOfEq _ _ (by
    simpa [K] using hfac)
  obtain ⟨A, hA, γ, p, hγp⟩ := CochainComplex.exists_acyclic_factorization_of_homotopy_comp_zero H
  obtain ⟨U, hxU, ⟨Hγ⟩⟩ := exists_restrict_homotopy_zero_of_acyclic hP hA γ x
  let RU := (restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)
  have Hsub : Homotopy (RU.map f₁ - RU.map f₂) 0 :=
    (Homotopy.ofEq (by rw [← Functor.map_sub, ← hγp, Functor.map_comp])).trans
      ((Hγ.compRight (RU.map p)).trans (Homotopy.ofEq zero_comp))
  exact ⟨U, hxU, ⟨Homotopy.equivSubZero.symm Hsub⟩⟩

/-- **Local chain representatives of derived maps** (Stacks Tag 08C9, second half): every morphism
`g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M` in `D(X.Modules)` from a strictly perfect
complex `P` is locally on `X` represented by an actual morphism of cochain complexes
`β : P|_U ⟶ M|_U`. -/
theorem exists_restrict_mapDerivedCategory_eq {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {P M : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P)
    (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj M) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (β : ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj M),
      ∀ [HasDerivedCategory.{v'} U.toScheme.Modules],
        (restrictFunctor U.ι).mapDerivedCategory.map g =
          (restrictFunctor U.ι).mapDerivedCategoryFactors.hom.app P ≫
            DerivedCategory.Q.map β ≫
            (restrictFunctor U.ι).mapDerivedCategoryFactors.inv.app M := by
  obtain ⟨M', h, s, hs, rfl⟩ := DerivedCategory.left_fac g
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hs
  obtain ⟨U, hxU, β, ⟨H⟩⟩ := exists_restrict_lift_homotopy_of_quasiIso hP s h x
  refine ⟨U, hxU, β, ?_⟩
  intro _
  let F := restrictFunctor U.ι
  let RU := F.mapHomologicalComplex (.up ℤ)
  have hQβ : DerivedCategory.Q.map β ≫ DerivedCategory.Q.map (RU.map s) =
      DerivedCategory.Q.map (RU.map h) := by
    rw [← DerivedCategory.Q.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy U.toScheme.Modules H
  have : IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map s)) := inferInstance
  rw [Functor.map_comp, Functor.map_inv,
    ← cancel_mono (F.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫
      F.mapDerivedCategoryFactors.hom.app M')]
  calc (F.mapDerivedCategory.map (DerivedCategory.Q.map h) ≫
          inv (F.mapDerivedCategory.map (DerivedCategory.Q.map s))) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫
        F.mapDerivedCategoryFactors.hom.app M'
    _ = F.mapDerivedCategory.map (DerivedCategory.Q.map h) ≫
          F.mapDerivedCategoryFactors.hom.app M' := by simp
    _ = F.mapDerivedCategoryFactors.hom.app P ≫ DerivedCategory.Q.map (RU.map h) :=
          F.mapDerivedCategoryFactors_hom_naturality h
    _ = F.mapDerivedCategoryFactors.hom.app P ≫
          DerivedCategory.Q.map β ≫ DerivedCategory.Q.map (RU.map s) := by rw [hQβ]
    _ = F.mapDerivedCategoryFactors.hom.app P ≫ DerivedCategory.Q.map β ≫
          F.mapDerivedCategoryFactors.inv.app M ≫
            F.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫
              F.mapDerivedCategoryFactors.hom.app M' := by
          rw [F.mapDerivedCategoryFactors_hom_naturality s, Iso.inv_hom_id_app_assoc]
    _ = (F.mapDerivedCategoryFactors.hom.app P ≫ DerivedCategory.Q.map β ≫
          F.mapDerivedCategoryFactors.inv.app M) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫
        F.mapDerivedCategoryFactors.hom.app M' := by simp only [Category.assoc]

end LocalDerivedMaps

end

end AlgebraicGeometry.Scheme.Modules
