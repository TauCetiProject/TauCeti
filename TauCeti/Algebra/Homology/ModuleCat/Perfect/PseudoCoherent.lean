/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.ModuleCat.Exact
import TauCeti.Algebra.Homology.ModuleCat.Extend
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution
import TauCeti.Algebra.Module.PseudoCoherent.ChainComplex
import TauCeti.Algebra.Module.PseudoCoherent.Homology

/-!
# Pseudo-coherent objects in the derived category of modules

A pseudo-coherent object admits a bounded-above representative of finite free modules.
Finite projective terms suffice: the bounded-above free replacement adds contractible
summands and preserves the upper bound. In particular every perfect object is pseudo-coherent.

Pseudo-coherence is invariant under shifts, and for a module placed in any single degree
it agrees with pseudo-coherence of that module. Over a left Noetherian ring,
pseudo-coherence of a derived object is equivalent to cohomology that is bounded above
and finitely generated in each degree. Perfection additionally requires a bounded
finite-projective model, which finitely generated bounded cohomology alone does not
guarantee: over a field's dual numbers the residue field has an infinite periodic free
resolution and nonzero self-Tor in arbitrarily negative degrees.

Derived extension of scalars along any homomorphism of commutative rings preserves
pseudo-coherence.

## References

* [Stacks Project, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q), for the definition.
* [Stacks Project, Tag 064T](https://stacks.math.columbia.edu/tag/064T), for the degree-zero case.
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E), for the Noetherian case.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w w' v u

namespace TauCeti.DerivedDeRham

variable (A : Type u) [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- A pseudo-coherent object of the derived category of left modules admits a bounded-above
representative whose terms are finite free. -/
def IsPseudoCoherent (K : DerivedCategory (ModuleCat.{v} A)) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (b : ℤ),
    P.IsStrictlyLE b ∧ (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧
      Nonempty (Q.obj P ≅ K)

end TauCeti.DerivedDeRham

namespace DerivedCategory

open TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- The bounded-above finite free model characterization of pseudo-coherence. -/
theorem isPseudoCoherent_iff (K : DerivedCategory (ModuleCat.{v} A)) :
    IsPseudoCoherent A K ↔
      ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (b : ℤ),
        P.IsStrictlyLE b ∧ (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧
          Nonempty (Q.obj P ≅ K) :=
  (Iff.rfl)

end DerivedCategory

namespace TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

namespace IsPseudoCoherent

variable {K L : DerivedCategory (ModuleCat.{v} A)}

/-- Pseudo-coherence is invariant under isomorphism in the derived category. -/
theorem of_iso (hK : IsPseudoCoherent A K) (e : K ≅ L) : IsPseudoCoherent A L := by
  obtain ⟨P, b, hP, hterms, ⟨eP⟩⟩ := (isPseudoCoherent_iff K).1 hK
  exact (isPseudoCoherent_iff L).2 ⟨P, b, hP, hterms, ⟨eP ≪≫ e⟩⟩

/-- Every shift of a pseudo-coherent object is pseudo-coherent. -/
theorem shift (hK : IsPseudoCoherent A K) (n : ℤ) : IsPseudoCoherent A (K⟦n⟧) := by
  obtain ⟨P, b, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
  refine (isPseudoCoherent_iff _).2 ⟨P⟦n⟧, b - n, P.isStrictlyLE_shift b n _ (by lia), ?_,
    ⟨(Q.commShiftIso n).app P ≪≫ (shiftFunctor _ n).mapIso e⟩⟩
  intro i
  have := (hterms (i + n)).1
  have := (hterms (i + n)).2
  let eX := (P.shiftFunctorObjXIso n i (i + n) rfl).toLinearEquiv.symm
  exact ⟨Module.Free.of_equiv eX, Module.Finite.equiv eX⟩

/-- A pseudo-coherent object has bounded-above cohomology. -/
theorem exists_isLE (hK : IsPseudoCoherent A K) : ∃ b : ℤ, DerivedCategory.IsLE K b := by
  obtain ⟨P, b, _, _, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
  exact ⟨b, TStructure.t.isLE_of_iso e b⟩

/-- A chosen complex representing a pseudo-coherent object receives a quasi-isomorphism
from a bounded-above finite free complex. -/
theorem exists_quasiIso {M : CochainComplex (ModuleCat.{v} A) ℤ}
    (hM : IsPseudoCoherent A (Q.obj M)) :
    ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (b : ℤ) (φ : P ⟶ M),
      P.IsStrictlyLE b ∧ (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧ QuasiIso φ := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff _).1 hM
  have (i : ℤ) : Projective (P.X i) := by
    have := (hterms i).1
    infer_instance
  have := CochainComplex.isKProjective_of_projective P b
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective P M e.hom
  refine ⟨P, b, φ, hP, hterms, ?_⟩
  rw [← isIso_Q_map_iff_quasiIso, hφ]
  infer_instance

end IsPseudoCoherent

instance : ObjectProperty.IsClosedUnderIsomorphisms (IsPseudoCoherent A) where
  of_iso e h := h.of_iso e

instance : ObjectProperty.IsStableUnderShift (IsPseudoCoherent A) ℤ where
  isStableUnderShiftBy n := ⟨fun _ h ↦ h.shift n⟩

end TauCeti.DerivedDeRham

namespace CochainComplex

open TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- A bounded-above complex of finite projective modules represents a pseudo-coherent object. -/
theorem isPseudoCoherent_Q_obj_of_finite_projective (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) :
    IsPseudoCoherent A (Q.obj P) := by
  obtain ⟨L, ⟨e⟩, hL, hterms⟩ := P.exists_homotopyEquiv_finite_free b hP
  exact (isPseudoCoherent_iff _).2 ⟨L, b, hL, hterms, ⟨(asIso (Q.map e.hom)).symm⟩⟩

end CochainComplex

namespace DerivedCategory

open TauCeti.DerivedDeRham

section

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- A shift of a derived object is pseudo-coherent exactly when the object is pseudo-coherent. -/
@[simp]
theorem isPseudoCoherent_shift_iff (K : DerivedCategory (ModuleCat.{v} A)) (n : ℤ) :
    IsPseudoCoherent A (K⟦n⟧) ↔ IsPseudoCoherent A K :=
  ⟨fun h ↦ (h.shift (-n)).of_iso ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app K),
    fun h ↦ h.shift n⟩

end

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Pseudo-coherence can equivalently be tested using bounded-above finite projective models. -/
theorem isPseudoCoherent_iff_exists_finite_projective (K : DerivedCategory (ModuleCat.{u} A)) :
    IsPseudoCoherent A K ↔
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ),
        P.IsStrictlyLE b ∧ (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
          Nonempty (Q.obj P ≅ K) := by
  constructor
  · intro hK
    obtain ⟨P, b, hP, hterms, e⟩ := (isPseudoCoherent_iff K).1 hK
    exact ⟨P, b, hP, fun i ↦ have := (hterms i).1; ⟨(hterms i).2, inferInstance⟩, e⟩
  · rintro ⟨P, b, _, hterms, ⟨e⟩⟩
    exact (P.isPseudoCoherent_Q_obj_of_finite_projective b hterms).of_iso e

/-- Over a left Noetherian ring, a derived object is pseudo-coherent exactly when its
cohomology is bounded above and each cohomology module is finitely generated. -/
theorem isPseudoCoherent_iff_boundedAbove_finite_homology [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) :
    IsPseudoCoherent A K ↔ (∃ b : ℤ, DerivedCategory.IsLE K b) ∧
      ∀ i, Module.Finite A ((homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  constructor
  · intro hK
    obtain ⟨P, _, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
    have hfin := homologyIn_Q_obj (P := ModuleCat.isFG A)
      (fun i ↦ (ModuleCat.isFG_iff _).2 (hterms i).2)
    exact ⟨hK.exists_isLE, fun i ↦ (ModuleCat.isFG_iff _).1 <|
      (homologyIn_iff K).1 ((homologyIn (ModuleCat.isFG A)).prop_of_iso e hfin) i⟩
  · rintro ⟨⟨b, _⟩, hfin⟩
    obtain ⟨P, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE b
    have hP (i : ℤ) : Module.Finite A (P.homology i) :=
      have := hfin i
      Module.Finite.equiv
        ((homologyFunctor _ i).mapIso e ≪≫ (homologyFunctorFactors _ i).app P).toLinearEquiv
    obtain ⟨L, φ, hL, _, hterms⟩ := P.exists_quasiIso_finite_free b hP
    exact (isPseudoCoherent_iff K).2 ⟨L, b, hL, hterms, ⟨asIso (Q.map φ) ≪≫ e.symm⟩⟩

end DerivedCategory

namespace TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Every perfect object is pseudo-coherent, over any ring. -/
theorem IsPerfect.isPseudoCoherent {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsPerfect A K) :
    IsPseudoCoherent A K := by
  obtain ⟨P, _, b, _, hb, hfin, hproj, e⟩ := (isPerfect_iff K).1 hK
  exact (DerivedCategory.isPseudoCoherent_iff_exists_finite_projective K).2
    ⟨P, b, hb, fun i ↦ ⟨hfin i, hproj i⟩, e⟩

end TauCeti.DerivedDeRham

namespace ModuleCat

open TauCeti TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

open HomologicalComplex in
/-- A module placed in a single degree is pseudo-coherent in the derived category exactly when
it admits an infinite resolution by finite free modules. -/
@[simp]
theorem isPseudoCoherent_singleFunctor_obj_iff (M : ModuleCat.{u} A) (n : ℤ) :
    IsPseudoCoherent A ((singleFunctor (ModuleCat.{u} A) n).obj M) ↔
      Huber.IsPseudoCoherentOver A M ⊤ := by
  constructor
  · intro h
    obtain ⟨P, b, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff _).1 h
    let eH (i : ℤ) : P.homology i ≅
        (DerivedCategory.homologyFunctor _ i).obj ((singleFunctor _ n).obj M) :=
      ((homologyFunctorFactors _ i).app P).symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso e
    have hExact (i : ℤ) (hi : i ≠ n) : P.ExactAt i :=
      (exactAt_iff_isZero_homology P i).2
        ((isZero_homologyFunctor_obj_singleFunctor_obj M hi).of_iso (eH i))
    have h := Huber.IsPseudoCoherentOver.homology P b n (fun i ↦ (hterms i).2)
      (fun i ↦ have := (hterms i).1; inferInstance) hExact
    exact h.of_equiv
      (eH n ≪≫ (singleFunctorCompHomologyFunctorIso _ n).app M).toLinearEquiv
  · intro h
    obtain ⟨P, π, hterms, _⟩ := h.exists_quasiIso_single₀
    have hfree (i : ℕ) : Module.Free A (P.X i) := by
      obtain ⟨_, ⟨e⟩⟩ := hterms i
      exact .of_equiv e.toLinearEquiv.symm
    have hfinite (i : ℕ) : Module.Finite A (P.X i) := by
      obtain ⟨_, ⟨e⟩⟩ := hterms i
      exact .equiv e.toLinearEquiv.symm
    let emb := ComplexShape.embeddingUpIntLE n
    let e := extendSingleIso emb M 0 n (by simp [emb])
    exact (isPseudoCoherent_iff _).2 ⟨P.extend emb, n, inferInstance,
      fun i ↦ ⟨inferInstance, inferInstance⟩,
      ⟨asIso (Q.map (extendMap π emb)) ≪≫ Q.mapIso e ≪≫
        (singleFunctorIsoCompQ _ n).symm.app M⟩⟩

end ModuleCat

namespace TauCeti.DerivedDeRham.IsPseudoCoherent

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- Derived scalar extension preserves pseudo-coherence along any homomorphism of commutative
rings. -/
theorem baseChange {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsPseudoCoherent A K)
    (f : A →+* B) : IsPseudoCoherent B ((derivedExtendScalars f).obj K) := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
  have (i : ℤ) : Module.Free A (P.X i) := (hterms i).1
  have (i : ℤ) : Module.Finite A (P.X i) := (hterms i).2
  have := CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b (fun _ ↦ inferInstance)
  let F := ModuleCat.extendScalars f
  let L := (complexBaseChange f).obj P
  have hL : L.IsStrictlyLE b :=
    HomologicalComplex.map_isStrictlySupported P F (ComplexShape.embeddingUpIntLE b)
  exact (isPseudoCoherent_iff _).2 ⟨L, b, hL,
    fun i ↦ ⟨ModuleCat.free_extendScalars_obj f (P.X i),
      ModuleCat.finite_extendScalars_obj f (P.X i)⟩,
    ⟨(derivedExtendScalarsKFlatIso f P).symm ≪≫ (derivedExtendScalars f).mapIso e⟩⟩

end TauCeti.DerivedDeRham.IsPseudoCoherent
