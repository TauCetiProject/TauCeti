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
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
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

In degree zero this recovers pseudo-coherence of a module. Over a left Noetherian ring,
pseudo-coherence of a derived object is equivalent to cohomology that is bounded above
and finitely generated in each degree. Perfection additionally requires a bounded
finite-projective model, which finitely generated bounded cohomology alone does not
guarantee: over a field's dual numbers the residue field has an infinite periodic free
resolution and nonzero self-Tor in arbitrarily negative degrees.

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

/-- The bounded-above finite free model characterization of pseudo-coherence. -/
theorem isPseudoCoherent_iff (K : DerivedCategory (ModuleCat.{v} A)) :
    IsPseudoCoherent A K ↔
      ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (b : ℤ),
        P.IsStrictlyLE b ∧ (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧
          Nonempty (Q.obj P ≅ K) :=
  (Iff.rfl)

variable {A}

namespace IsPseudoCoherent

variable {K L : DerivedCategory (ModuleCat.{v} A)}

/-- Pseudo-coherence is invariant under isomorphism in the derived category. -/
theorem of_iso (hK : IsPseudoCoherent A K) (e : K ≅ L) : IsPseudoCoherent A L := by
  obtain ⟨P, b, hP, hterms, ⟨eP⟩⟩ := (isPseudoCoherent_iff A K).1 hK
  exact (isPseudoCoherent_iff A L).2 ⟨P, b, hP, hterms, ⟨eP ≪≫ e⟩⟩

/-- A pseudo-coherent object has bounded-above cohomology. -/
theorem exists_isLE (hK : IsPseudoCoherent A K) : ∃ b : ℤ, DerivedCategory.IsLE K b := by
  obtain ⟨P, b, _, _, ⟨e⟩⟩ := (isPseudoCoherent_iff A K).1 hK
  exact ⟨b, TStructure.t.isLE_of_iso e b⟩

/-- A chosen complex representing a pseudo-coherent object receives a quasi-isomorphism
from a bounded-above finite free complex. -/
theorem exists_quasiIso {M : CochainComplex (ModuleCat.{v} A) ℤ}
    (hM : IsPseudoCoherent A (Q.obj M)) :
    ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (b : ℤ) (φ : P ⟶ M),
      P.IsStrictlyLE b ∧ (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧ QuasiIso φ := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff A _).1 hM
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

end TauCeti.DerivedDeRham

namespace CochainComplex

open TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- A bounded-above complex of finite projective modules represents a pseudo-coherent object.
The bounded-above free replacement keeps the same upper bound. -/
theorem isPseudoCoherent_Q_obj_of_finite_projective (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) :
    IsPseudoCoherent A (Q.obj P) := by
  obtain ⟨L, ⟨e⟩, hL, hterms⟩ := P.exists_homotopyEquiv_finite_free b hP
  exact (isPseudoCoherent_iff A _).2 ⟨L, b, hL, hterms, ⟨(asIso (Q.map e.hom)).symm⟩⟩

end CochainComplex

namespace DerivedCategory

open TauCeti.DerivedDeRham

variable {A : Type u} [Ring A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Pseudo-coherence can equivalently be tested using bounded-above finite projective models. -/
theorem isPseudoCoherent_iff_exists_finite_projective (K : DerivedCategory (ModuleCat.{u} A)) :
    IsPseudoCoherent A K ↔
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ),
        P.IsStrictlyLE b ∧ (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
          Nonempty (Q.obj P ≅ K) := by
  constructor
  · intro hK
    obtain ⟨P, b, hP, hterms, e⟩ := (isPseudoCoherent_iff A K).1 hK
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
    refine ⟨hK.exists_isLE, fun i ↦ ?_⟩
    obtain ⟨P, _, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff A K).1 hK
    have : Module.Finite A (P.homology i) :=
      have := (hterms i).2
      inferInstance
    let eH : P.homology i ≅ (homologyFunctor _ i).obj K :=
      ((homologyFunctorFactors _ i).app P).symm ≪≫ (homologyFunctor _ i).mapIso e
    exact Module.Finite.equiv eH.toLinearEquiv
  · rintro ⟨⟨b, _⟩, hfin⟩
    obtain ⟨P, _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE b
    have hP (i : ℤ) : Module.Finite A (P.homology i) :=
      have := hfin i
      Module.Finite.equiv
        ((homologyFunctor _ i).mapIso e ≪≫ (homologyFunctorFactors _ i).app P).toLinearEquiv
    obtain ⟨L, φ, hL, _, hterms⟩ := P.exists_quasiIso_finite_free b hP
    exact (isPseudoCoherent_iff A K).2 ⟨L, b, hL, hterms, ⟨asIso (Q.map φ) ≪≫ e.symm⟩⟩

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
/-- A module in degree zero is pseudo-coherent in the derived category exactly when it admits
an infinite resolution by finite free modules. -/
@[simp]
theorem isPseudoCoherent_singleFunctor_obj_zero_iff (M : ModuleCat.{u} A) :
    IsPseudoCoherent A ((singleFunctor (ModuleCat.{u} A) 0).obj M) ↔
      Huber.IsPseudoCoherentOver A M ⊤ := by
  constructor
  · intro h
    obtain ⟨P, b, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff A _).1 h
    let eH (i : ℤ) : P.homology i ≅
        (DerivedCategory.homologyFunctor _ i).obj ((singleFunctor _ 0).obj M) :=
      ((homologyFunctorFactors _ i).app P).symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso e
    have hExact (i : ℤ) (hi : i ≠ 0) : P.ExactAt i :=
      (exactAt_iff_isZero_homology P i).2
        ((isZero_homologyFunctor_obj_singleFunctor_obj M hi).of_iso (eH i))
    have h := Huber.IsPseudoCoherentOver.homology P b 0 (fun i ↦ (hterms i).2)
      (fun i ↦ have := (hterms i).1; inferInstance) hExact
    exact h.of_equiv
      (eH 0 ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app M).toLinearEquiv
  · intro h
    obtain ⟨P, π, hterms, _⟩ := h.exists_quasiIso_single₀
    have hfree (i : ℕ) : Module.Free A (P.X i) := by
      obtain ⟨_, ⟨e⟩⟩ := hterms i
      exact .of_equiv e.toLinearEquiv.symm
    have hfinite (i : ℕ) : Module.Finite A (P.X i) := by
      obtain ⟨_, ⟨e⟩⟩ := hterms i
      exact .equiv e.toLinearEquiv.symm
    let emb := ComplexShape.embeddingDownNat
    let e := extendSingleIso emb M 0 0 rfl
    exact (isPseudoCoherent_iff A _).2 ⟨P.extend emb, 0, inferInstance,
      fun i ↦ ⟨inferInstance, inferInstance⟩,
      ⟨asIso (Q.map (extendMap π emb)) ≪≫ Q.mapIso e ≪≫
        (singleFunctorIsoCompQ _ 0).symm.app M⟩⟩

end ModuleCat

namespace TauCeti.DerivedDeRham.IsPseudoCoherent

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- Derived scalar extension preserves pseudo-coherence along any homomorphism of commutative
rings. On a bounded-above finite free representative the comparison is the component of
`TauCeti.derivedExtendScalarsCounit`, hence natural in maps of representatives. -/
theorem baseChange {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsPseudoCoherent A K)
    (f : A →+* B) : IsPseudoCoherent B ((derivedExtendScalars f).obj K) := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff A K).1 hK
  have (i : ℤ) : Module.Free A (P.X i) := (hterms i).1
  have (i : ℤ) : Module.Finite A (P.X i) := (hterms i).2
  have := CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b (fun _ ↦ inferInstance)
  let F := ModuleCat.extendScalars f
  let L := (complexBaseChange f).obj P
  have hL : L.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff L b).2 fun i hi ↦
    F.map_isZero (P.isZero_of_isStrictlyLE b i hi)
  exact (isPseudoCoherent_iff B _).2 ⟨L, b, hL,
    fun i ↦ ⟨ModuleCat.free_extendScalars_obj f (P.X i),
      ModuleCat.finite_extendScalars_obj f (P.X i)⟩,
    ⟨(derivedExtendScalarsKFlatIso f P).symm ≪≫ (derivedExtendScalars f).mapIso e⟩⟩

end TauCeti.DerivedDeRham.IsPseudoCoherent
