/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Noetherian induction for coherent cohomology

On a Noetherian scheme over a Noetherian ring, a coherent module has finite cohomology if every
coherent module on every nonempty closed subscheme admits a morphism to a coherent module with
finite cohomology that is an isomorphism on a nonempty open. The induction enlarges the open of
vanishing by applying the comparison on the scheme-theoretic support.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

private theorem finite_cohomology_of_isIso_restrict (R : Type u) [CommRing R] [IsNoetherianRing R]
    {Z : Scheme.{u}} [Z.Over (Spec (.of R))] [IsLocallyNoetherian Z]
    {M N : Z.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation] (f : M ⟶ N)
    (W : Z.Opens) [IsIso ((restrictFunctor W.ι).map f)]
    (finite_of_vanishing : ∀ (E : Z.Modules) [E.IsFinitePresentation],
      IsZero (E.restrict W.ι) → ∀ n, Module.Finite R (Cohomology E n))
    (hN : ∀ n, Module.Finite R (Cohomology N n)) (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  refine finite_cohomology_of_kernel_cokernel R f (fun n ↦ ?_) (fun n ↦ ?_) hN q
  · exact finite_of_vanishing (kernel f)
      ((isZero_kernel_of_mono ((restrictFunctor W.ι).map f)).of_iso
        (PreservesKernel.iso (restrictFunctor W.ι) f)) n
  · exact finite_of_vanishing (cokernel f)
      ((isZero_cokernel_of_epi ((restrictFunctor W.ι).map f)).of_iso
        (PreservesCokernel.iso (restrictFunctor W.ι) f)) n

/-- Finite cohomology for coherent modules on a Noetherian scheme follows from generic
finite-cohomology comparisons on all its nonempty closed subschemes. -/
theorem finite_cohomology_of_generic_approximation (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsNoetherian X]
    (G : X.Modules) [G.IsFinitePresentation]
    (approximation : ∀ (I : X.IdealSheafData) [Nonempty I.subscheme]
      (M : I.subscheme.Modules) [M.IsFinitePresentation],
      ∃ (N : I.subscheme.Modules) (_ : N.IsFinitePresentation)
        (f : M ⟶ N) (W : I.subscheme.Opens),
        (W : Set I.subscheme).Nonempty ∧ IsIso ((restrictFunctor W.ι).map f) ∧
          ∀ q, Module.Finite R (Cohomology N q)) :
    ∀ q, Module.Finite R (Cohomology G q) := by
  suffices h : ∀ (U : X.Opens) (M : X.Modules) [M.IsFinitePresentation],
      IsZero (M.restrict U.ι) → ∀ q, Module.Finite R (Cohomology M q) by
    exact h ⊥ G (isZero_restrict_bot G)
  intro U
  induction U using WellFoundedGT.induction with
  | _ U ih =>
    intro M _ hU q
    let hM (V : X.affineOpens) : Module.Finite Γ(X, V) Γ(M, V) :=
      M.finite_sections_of_isAffineOpen V V.property
    let I := M.annihilator hM
    let i := I.subschemeι
    let L := (pullback i).obj M
    have : IsIso ((pullbackPushforwardAdjunction i).unit.app M) :=
      isIso_unit_app_of_ker_ideal_le_annihilator i M fun V ↦ by
        -- Unfold the inclusion to identify its kernel ideal with the annihilator.
        change I.subschemeι.ker.ideal V ≤ _
        rw [IdealSheafData.ker_subschemeι, M.annihilator_ideal hM V]
    have push_iff (E : I.subscheme.Modules) [E.IsQuasicoherent] (n : ℕ) :
        Module.Finite R (Cohomology ((pushforward i).obj E) n) ↔
          Module.Finite R (Cohomology E n) :=
      i.moduleFinite_cohomology_pushforward_iff_of_isAffineHom R E n
    suffices hL : Module.Finite R (Cohomology L q) by
      have : Module.Finite R (Cohomology ((pullback i ⋙ pushforward i).obj M) q) :=
        (push_iff L q).mpr hL
      exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R
        (asIso ((pullbackPushforwardAdjunction i).unit.app M)).symm q)
    rcases isEmpty_or_nonempty I.subscheme with hEmpty | hNonempty
    · have := subsingleton_cohomology_of_isEmpty L q
      exact Module.Finite.of_finite
    have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
    obtain ⟨N, _, f, W, hW, hIso, hN⟩ := approximation I L
    have hDisjoint : Disjoint (U : Set X) (Set.range i) := by
      -- Unfold the inclusion to rewrite its range as the support of the ideal.
      change Disjoint (U : Set X) (Set.range I.subschemeι)
      rw [I.range_subschemeι]
      exact M.disjoint_support_annihilator_of_isZero_restrict hM U hU
    obtain ⟨V, hUV, hVW⟩ := i.exists_lt_and_preimage_le U hDisjoint W hW
    have finite_of_vanishing (E : I.subscheme.Modules) [E.IsFinitePresentation]
        (hE : IsZero (E.restrict W.ι)) (n : ℕ) :
        Module.Finite R (Cohomology E n) :=
      (push_iff E n).mp (ih V hUV ((pushforward i).obj E)
        (isZero_restrict_pushforward_of_preimage_le i E hVW hE) n)
    exact finite_cohomology_of_isIso_restrict R f W finite_of_vanishing hN q

end AlgebraicGeometry.Scheme.Modules
