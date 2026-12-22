/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Lifting
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Local lifting from strictly perfect complexes

A bounded complex of finite locally free sheaves behaves locally like a complex of projectives.
If the source vanishes below degree `a`, a chain map to a complex exact in degrees at least
`a` is locally nullhomotopic. Applied to a mapping cone this allows us to lift a chain map
up to homotopy across a cohomology isomorphism above `a` that is surjective at `a`.

Consequently every derived morphism out of a strictly perfect complex has a chain representative
near each point, and two representatives of the same morphism are locally homotopic. For both
statements we split the denominator of a right fraction locally up to homotopy.

The same statements hold in the derived category. A derived morphism from such a complex,
concentrated in degrees `≥ a`, to an object without cohomology in degrees `≥ a` vanishes near each
point (`exists_restrict_derivedRestrict_map_eq_zero`). Hence a derived morphism from it lifts
locally through any morphism that is an isomorphism on cohomology above `a` and an epimorphism at
`a` (`exists_restrict_derivedRestrict_lift`).

The proof shortens the support of the *map*, leaving the source intact. At each step a local
lift of its highest component determines a single cochain of degree `-1`. Subtracting its
boundary lowers the upper bound by one. The lower bound on the source makes this a finite
process, so the final neighbourhood is still open.

## References

* [The Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8).
* [The Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9).
* Christian Merten, [Tau Ceti #43025](https://github.com/TauCetiProject/TauCeti/pull/43025),
  for the local lifting argument using restriction and mapping cones.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace AlgebraicGeometry.Scheme.Modules

universe u v v'

variable {X : Scheme.{u}} {P K M N : CochainComplex X.Modules ℤ}

open HomComplex in
/-- Kill the last possibly nonzero component of the map on a neighbourhood of `x`. -/
private theorem exists_restrict_homotopy_step (f : P ⟶ K) (b : ℤ)
    (hf : ∀ i > b, f.f i = 0) (hP : isFiniteLocallyFree X (P.X b)) (hK : K.ExactAt b)
    (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ j.opensRange)
      (g : ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj K),
      (∀ i ≥ b, g.f i = 0) ∧
        Nonempty (Homotopy (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map f) g) := by
  have hS := (K.exactAt_iff' (b - 1) b (b + 1) (by simp) (by simp)).mp hK
  have hz : f.f b ≫ K.d b (b + 1) = 0 := by
    rw [f.comm, hf _ (by lia), comp_zero]
  obtain ⟨V, j, hj, hx, t, ht⟩ := exists_restrict_lift_of_exact hP hS (f.f b) hz x
  let F := (restrictFunctor j).mapHomologicalComplex (.up ℤ)
  let A : CochainComplex V.Modules ℤ := F.obj P
  let B : CochainComplex V.Modules ℤ := F.obj K
  let s : A.X b ⟶ B.X (b - 1) := t
  have hs : s ≫ B.d (b - 1) b = (F.map f).f b := ht
  let z := Cochain.single s (-1)
  let h (i k : ℤ) (hik : (ComplexShape.up ℤ).Rel k i) := z.v i k (by simp at hik; lia)
  refine ⟨V, j, hj, hx, F.map f - Homotopy.nullHomotopicMap' h, ?_,
    ⟨Homotopy.equivSubZero.symm ((Homotopy.ofEq (sub_sub_cancel _ _)).trans
      (Homotopy.nullHomotopy' h))⟩⟩
  intro i hi
  rw [sub_f_apply, Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1)
    (by simp) (by simp)]
  have hnext : h (i + 1) i (by simp) = 0 := Cochain.single_v_eq_zero _ _ _ _ _ (by lia)
  rw [hnext, comp_zero, zero_add]
  rcases hi.eq_or_lt with rfl | hlt
  · have hprev : h b (b - 1) (by simp) = s := Cochain.single_v ..
    rw [hprev, hs, sub_self]
  · have hprev : h i (i - 1) (by simp) = 0 := Cochain.single_v_eq_zero _ _ _ _ _ (by lia)
    simp [hprev, F, hf i hlt]

/-- Descend through the finite range of degrees in which the map can be nonzero. -/
private theorem exists_restrict_homotopy_zero_aux (a : ℤ) (n : ℕ) [P.IsStrictlyGE a]
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (hK : ∀ i ≥ a, K.ExactAt i)
    (f : P ⟶ K) (hf : ∀ i ≥ a + n, f.f i = 0) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
      Nonempty (Homotopy (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map f) 0) := by
  induction n generalizing X with
  | zero =>
    have hz : f = 0 := by
      refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
      rcases lt_or_ge i a with hi | hi
      · exact (P.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
      · exact hf i (by lia)
    exact ⟨X, 𝟙 X, inferInstance, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩,
      ⟨Homotopy.ofEq (by rw [hz, Functor.map_zero])⟩⟩
  | succ n ih =>
    obtain ⟨V, j, hj, hx, g, hg, ⟨H⟩⟩ := exists_restrict_homotopy_step f (a + n)
      (fun i hi ↦ hf i (by lia)) (hP _) (hK _ (by lia)) x
    obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
    let F := restrictFunctor j
    have hV (i : ℤ) : isFiniteLocallyFree V (F.obj (P.X i)) := by
      obtain ⟨_, _⟩ := hP i
      exact (isFiniteLocallyFree V).prop_of_iso ((restrictFunctorIsoPullback j).app _).symm
        ⟨isLocallyFree_pullback j _, isFinitePresentation_pullback j _⟩
    obtain ⟨W, k, hk, hy, ⟨H'⟩⟩ := ih hV (fun i hi ↦ (hK i hi).map F) g hg y
    obtain ⟨w, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    let e := Functor.mapHomologicalComplexCompIso (restrictFunctorComp k j).symm (.up ℤ)
    have H'' := ((restrictFunctor k).mapHomotopy H).trans H'
    refine ⟨W, k ≫ j, inferInstance, Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩, ⟨?_⟩⟩
    refine H''.compLeftRightOfEq (e.inv.app P) (e.hom.app K) ?_ (by simp)
    rw [← Functor.comp_map, e.hom.naturality, Iso.inv_hom_id_app_assoc]

/-- Any map from a complex of finite locally free sheaves concentrated in `[a,b]` to a
complex exact from degree `a` onwards is locally nullhomotopic. -/
theorem exists_restrict_homotopy_zero (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (hK : ∀ i ≥ a, K.ExactAt i)
    (f : P ⟶ K) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
      Nonempty (Homotopy (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map f) 0) :=
  exists_restrict_homotopy_zero_aux a (b + 1 - a).toNat hP hK f
    (fun i hi ↦ (P.isZero_of_isStrictlyLE b i (by lia)).eq_of_src _ _) x

/-- **Local lifting up to chain homotopy** (Stacks, Tag 08C8). If `φ` is an isomorphism on
cohomology above `a` and an epimorphism at `a`, any map to its target from a complex of
finite locally free sheaves concentrated in `[a,b]` lifts locally up to homotopy. -/
theorem exists_restrict_lift_homotopy (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (φ : M ⟶ N)
    (hepi : Epi (homologyMap φ a)) (hiso : ∀ i > a, IsIso (homologyMap φ i))
    (f : P ⟶ N) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ j.opensRange)
      (g : ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj M),
      Nonempty (Homotopy (g ≫ ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map φ)
        (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map f)) := by
  have hc (i : ℤ) (hi : a ≤ i) : (mappingCone φ).ExactAt i := by
    have := hiso (i + 1) (by lia)
    refine (exactAt_mappingCone_iff φ i).mpr ⟨?_, inferInstance⟩
    rcases hi.eq_or_lt with rfl | hlt
    · exact hepi
    · have := hiso i hlt
      infer_instance
  obtain ⟨V, j, hj, hx, ⟨H⟩⟩ := exists_restrict_homotopy_zero a b hP hc
    (f ≫ mappingCone.inr φ) x
  let F := (restrictFunctor j).mapHomologicalComplex (.up ℤ)
  let Q := HomotopyCategory.quotient V.Modules (.up ℤ)
  -- Transfer the nullhomotopy to the cone of the restricted map.
  have hz : Q.map (F.map f) ≫ Q.map (mappingCone.inr (F.map φ)) = 0 := by
    let e := mappingCone.mapHomologicalComplexIso φ (restrictFunctor j)
    have he : F.map (f ≫ mappingCone.inr φ) ≫ e.hom =
        F.map f ≫ mappingCone.inr (F.map φ) := by
      rw [Functor.map_comp, Category.assoc, mappingCone.map_inr]
    rw [← Q.map_comp, ← he, Q.map_comp, HomotopyCategory.eq_of_homotopy _ _ H,
      Functor.map_zero, zero_comp]
  -- Exactness of Hom(P, -) on the cone triangle now gives the desired homotopy class.
  obtain ⟨g, hg⟩ := (mappingCone.triangleh (F.map φ)).coyoneda_exact₂
    (HomotopyCategory.mappingCone_triangleh_distinguished _) (Q.map (F.map f)) hz
  obtain ⟨t, rfl⟩ := Q.map_surjective g
  refine ⟨V, j, hj, hx, t, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp]
  exact hg.symm

/-- A quasi-isomorphism to a bounded complex of finite locally free sheaves has a local
right inverse up to homotopy. -/
theorem exists_restrict_homotopy_section (hb : bounded X.Modules P)
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (s : K ⟶ P) [QuasiIso s] (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ j.opensRange)
      (t : ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj K),
      Nonempty (Homotopy (t ≫ ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map s)
        (𝟙 _)) := by
  obtain ⟨a, b, ha, hb⟩ := (bounded_iff _ P).mp hb
  obtain ⟨V, j, hj, hx, t, ⟨H⟩⟩ :=
    exists_restrict_lift_homotopy a b hP s inferInstance (fun _ _ ↦ inferInstance) (𝟙 P) x
  exact ⟨V, j, hj, hx, t, ⟨H.trans (Homotopy.ofEq (by rw [CategoryTheory.Functor.map_id]))⟩⟩

open DerivedCategory

variable [HasDerivedCategory.{v} X.Modules]

/-- **Local representatives** (Stacks, Tag 08C9 (1)). A derived morphism out of a bounded
complex of finite locally free sheaves is represented near each point by a chain map.
The same representative works for every model of the local derived category. -/
theorem exists_restrict_mapDerivedCategory_eq (hb : bounded X.Modules P)
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (u : Q.obj P ⟶ Q.obj M) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ j.opensRange)
      (g : ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P ⟶
        ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj M),
      ∀ [HasDerivedCategory.{v'} V.Modules],
        j.derivedRestrict.map u ≫ (restrictFunctor j).mapDerivedCategoryFactors.hom.app M =
          (restrictFunctor j).mapDerivedCategoryFactors.hom.app P ≫ Q.map g := by
  obtain ⟨K, s, hs, f, hu⟩ := right_fac u
  have hsu : Q.map s ≫ u = Q.map f := by rw [hu, IsIso.hom_inv_id_assoc]
  have : QuasiIso s := (isIso_Q_map_iff_quasiIso X.Modules s).mp hs
  obtain ⟨V, j, hj, hx, t, ⟨H⟩⟩ := exists_restrict_homotopy_section hb hP s x
  let F := restrictFunctor j
  let R := F.mapHomologicalComplex (.up ℤ)
  refine ⟨V, j, hj, hx, t ≫ R.map f, ?_⟩
  intro _
  have ht : Q.map t ≫ Q.map (R.map s) = 𝟙 _ := by
    rw [← Q.map_comp, Q_map_eq_of_homotopy V.Modules H, Q.map_id]
  let e := F.mapDerivedCategoryFactors
  have hfac : Q.map (R.map s) ≫ e.inv.app P ≫ F.mapDerivedCategory.map u ≫ e.hom.app M =
      Q.map (R.map f) := by
    rw [← cancel_epi (e.hom.app K), ← F.mapDerivedCategoryFactors_hom_naturality_assoc,
      Iso.hom_inv_id_app_assoc, ← F.mapDerivedCategoryFactors_hom_naturality f,
      ← Functor.map_comp_assoc, hsu]
  rw [Q.map_comp, ← hfac, ← Category.assoc (Q.map t), ht, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

/-- **Local homotopy uniqueness** (Stacks, Tag 08C9 (2)). Two maps from a bounded complex
of finite locally free sheaves that agree in the derived category are locally homotopic. -/
theorem exists_restrict_homotopy_of_Q_map_eq (hb : bounded X.Modules P)
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (f g : P ⟶ M) (h : Q.map f = Q.map g) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
      Nonempty (Homotopy (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map f)
        (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).map g)) := by
  obtain ⟨K, s, hs, ⟨H⟩⟩ := exists_quasiIso_homotopy_of_Q_map_eq f g h
  obtain ⟨V, j, hj, hx, t, ⟨Ht⟩⟩ := exists_restrict_homotopy_section hb hP s x
  let R := (restrictFunctor j).mapHomologicalComplex (.up ℤ)
  have H' (a : P ⟶ M) : Homotopy (t ≫ R.map (s ≫ a)) (R.map a) :=
    (Homotopy.ofEq (by rw [R.map_comp, ← Category.assoc])).trans
      ((Ht.compRight _).trans (Homotopy.ofEq (Category.id_comp _)))
  exact ⟨V, j, hj, hx, ⟨(H' f).symm.trans
    ((((restrictFunctor j).mapHomotopy H).compLeft t).trans (H' g))⟩⟩

/-- **Local vanishing in the derived category.** A derived morphism from a bounded complex of
finite locally free sheaves concentrated in degrees `≥ a` to an object of `D(𝒪_X)` without
cohomology in degrees `≥ a` vanishes near each point, for every model of the local derived
category. -/
theorem exists_restrict_derivedRestrict_map_eq_zero (hb : bounded X.Modules P)
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (a : ℤ) [P.IsStrictlyGE a]
    {C : DerivedCategory X.Modules}
    (hC : ∀ i, a ≤ i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj C))
    (u : Q.obj P ⟶ C) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
      ∀ [HasDerivedCategory.{v'} V.Modules], j.derivedRestrict.map u = 0 := by
  obtain ⟨_, b, _, _⟩ := (bounded_iff _ P).mp hb
  -- Represent `C` by a complex `C'`, which is exact in degrees `≥ a`.
  let e := Q.objObjPreimageIso C
  have hC' (i : ℤ) (hi : a ≤ i) : (Q.objPreimage C).ExactAt i := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((homologyFunctorFactors X.Modules i).app _).isZero_iff.1
      (((DerivedCategory.homologyFunctor X.Modules i).mapIso e).isZero_iff.2 (hC i hi))
  obtain ⟨V, j, _, hx, k, hk⟩ := exists_restrict_mapDerivedCategory_eq hb hP (u ≫ e.inv) x
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  let R := (restrictFunctor j).mapHomologicalComplex (.up ℤ)
  -- The chain representative `k` is locally nullhomotopic.
  obtain ⟨W, j', _, hy, ⟨H⟩⟩ := exists_restrict_homotopy_zero (P := R.obj P)
    (K := R.obj (Q.objPreimage C)) a b (fun i ↦ isFiniteLocallyFree_restrict j (hP i))
    (fun i hi ↦ (hC' i hi).map (restrictFunctor j)) k y
  obtain ⟨w, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
  refine ⟨W, j' ≫ j, inferInstance, Scheme.Hom.mem_opensRange.mpr ⟨w, rfl⟩, ?_⟩
  intro _
  let := HasDerivedCategory.standard V.Modules
  let F := (restrictFunctor j').mapDerivedCategoryFactors
  have hk' : j'.derivedRestrict.map (Q.map k) = 0 := by
    rw [← cancel_mono (F.hom.app _), zero_comp]
    exact (F.hom.naturality k).trans (by
      simp [Q_map_eq_of_homotopy W.Modules H])
  have h0 : j'.derivedRestrict.map (j.derivedRestrict.map (u ≫ e.inv)) = 0 := by
    rw [← cancel_mono (j'.derivedRestrict.map
      ((restrictFunctor j).mapDerivedCategoryFactors.hom.app _)), ← Functor.map_comp, hk,
      Functor.map_comp, hk', comp_zero, zero_comp]
  have h1 : (j' ≫ j).derivedRestrict.map (u ≫ e.inv) = 0 := by
    rw [← NatIso.naturality_1 (Scheme.Hom.derivedRestrictComp j' j _ rfl) (u ≫ e.inv),
      Functor.comp_map, h0, zero_comp, comp_zero]
  rw [← cancel_mono ((j' ≫ j).derivedRestrict.map e.inv), ← Functor.map_comp, h1, zero_comp]

/-- **Local lifting in the derived category** (Stacks, Tag 08C8, in derived form). If
`f : A ⟶ B` in `D(𝒪_X)` induces an epimorphism on `Hᵃ` and isomorphisms on `Hⁱ` for `i > a`, a
morphism to `B` from a bounded complex of finite locally free sheaves concentrated in degrees `≥ a`
lifts through `f` near each point, for every model of the local derived category. -/
theorem exists_restrict_derivedRestrict_lift (hb : bounded X.Modules P)
    (hP : ∀ i, isFiniteLocallyFree X (P.X i)) (a : ℤ) [P.IsStrictlyGE a]
    {A B : DerivedCategory X.Modules} (f : A ⟶ B)
    (hepi : Epi ((DerivedCategory.homologyFunctor X.Modules a).map f))
    (hiso : ∀ i, a < i → IsIso ((DerivedCategory.homologyFunctor X.Modules i).map f))
    (g : Q.obj P ⟶ B) (x : X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ j.opensRange ∧
      ∀ [HasDerivedCategory.{v'} V.Modules], ∃ h : j.derivedRestrict.obj (Q.obj P) ⟶
        j.derivedRestrict.obj A, h ≫ j.derivedRestrict.map f = j.derivedRestrict.map g := by
  obtain ⟨C, v, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  let H := DerivedCategory.homologyFunctor X.Modules 0
  -- The cone of `f` has no cohomology in degrees `≥ a`, by the long exact sequence.
  have hC (i : ℤ) (hi : a ≤ i) : IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj C) := by
    have h₁ : Epi ((H.shift i).map f) := by
      rcases hi.eq_or_lt with rfl | hlt
      · exact hepi
      · have := hiso i hlt
        exact (inferInstance : Epi ((DerivedCategory.homologyFunctor X.Modules i).map f))
    have h₂ : Mono ((H.shift (i + 1)).map f) := by
      have := hiso (i + 1) (by lia)
      exact (inferInstance : Mono ((DerivedCategory.homologyFunctor X.Modules (i + 1)).map f))
    exact (H.homologySequence_exact₃ _ hT i (i + 1) rfl).isZero_X₂
      ((H.homologySequence_epi_shift_map_mor₁_iff _ hT i).1 h₁)
      ((H.homologySequence_mono_shift_map_mor₁_iff _ hT i (i + 1) rfl).1 h₂)
  obtain ⟨V, j, _, hx, hz⟩ := exists_restrict_derivedRestrict_map_eq_zero hb hP a hC (g ≫ v) x
  refine ⟨V, j, inferInstance, hx, ?_⟩
  intro _
  obtain ⟨h, hh⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (j.derivedRestrict.map_distinguished _ hT) (j.derivedRestrict.map g)
    (by simpa using hz)
  exact ⟨h, hh.symm⟩

end AlgebraicGeometry.Scheme.Modules
