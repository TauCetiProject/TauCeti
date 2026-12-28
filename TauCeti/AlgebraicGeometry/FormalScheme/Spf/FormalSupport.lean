/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import Mathlib.RingTheory.Support

import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Stalk

/-!
# Formal support on an affine formal scheme

For a noetherian adic ring `A`, the closed formal subscheme `Spf (A ⧸ J)` of `Spf A` is cut out
by the kernel of the morphism on structure sheaves. Its powers are the kernels for the
corresponding powers of `J`. For a finite module `M`, the annihilator of the associated sheaf
`M^Δ` is the kernel for `Ann M`. Thus one can test annihilation by any fixed power over `A`.

The affine support criterion `Spf.formallySupported_completedTilde_iff` identifies formal support
of `M^Δ` on `Spf (A ⧸ J)` with containment of the support of `M` in `V(J)` in `Spec A`. Testing
this on quotient modules shows that the formally supported subcategory determines the radical
of `J` and conversely
(`IdealSheafData.formallySupported_ker_ofSpfMap_quotientMk_eq_formallySupported_iff`).

This distinction matters even for the structure sheaf. On the formal spectrum of a complete
noetherian local domain with its maximal-ideal topology,
every proper ideal defines the same one-point space, but only the zero ideal formally
supports the structure sheaf.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Appendix B.1.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, §10.10.
-/

public section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open SheafOfModules.Submodule

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

namespace Spf

open IdealSheafData

variable [IsNoetherianRing A]

/-- The annihilator ideal sheaf of `M^Δ` cuts out the closed formal subscheme
`Spf (A ⧸ Ann M)`. -/
theorem annihilator_pullbackTilde_obj (M : ModuleCat.{u} A) [Module.Finite A M] :
    SheafOfModules.annihilator (R := (ofSpf A).sheaf) ((pullbackTilde A).obj M) =
      ker (ofSpfMap (Ideal.Quotient.mk (Module.annihilator A M))
        (QuotientRing.isOpenQuotientMap_mk _).continuous) := by
  refine ext_sections (R := (ofSpf A).sheaf) fun U ↦ ?_
  induction U using Opposite.rec
  ext s
  rw [SheafOfModules.mem_annihilator_sections_iff_forall_germ_smul,
    mem_sections_iff_forall_germ_mem]
  refine forall_congr' fun (p : carrier A) ↦ forall_congr' fun hp ↦ ?_
  rw [stalkIdeal_ker_ofSpfMap_quotientMk, ← algebraMap_stalk_ofSpf_eq_comp]
  refine Iff.trans ?_ (SetLike.ext_iff.mp (pullbackTilde.annihilator_stalk p M) _)
  exact (Module.mem_annihilator (R := (ofSpf A).presheaf.stalk p)
    (M := (Modules.stalkFunctor (ofSpf A) p).obj ((pullbackTilde A).obj M))).symm

/-- A power of the ideal sheaf of `Spf (A ⧸ J)` kills `M^Δ` exactly when the same power of
`J` kills `M`. This includes the zeroth power, which detects the zero module. -/
@[simp]
theorem pow_le_annihilator_pullbackTilde_obj_iff (J : Ideal A) (n : ℕ) (M : ModuleCat.{u} A)
    [Module.Finite A M] :
    ker (ofSpfMap (Ideal.Quotient.mk J) (QuotientRing.isOpenQuotientMap_mk J).continuous) ^ n ≤
      SheafOfModules.annihilator (R := (ofSpf A).sheaf) ((pullbackTilde A).obj M) ↔
    J ^ n ≤ Module.annihilator A M := by
  rw [annihilator_pullbackTilde_obj, ← ker_ofSpfMap_quotientMk_pow,
    ker_ofSpfMap_quotientMk_le_ker_iff]

/-- Formal support of a finite module on an affine formal scheme is equivalent to
annihilation by a single positive power of the defining ideal. -/
theorem formallySupported_pullbackTilde_iff_exists_pow_le_annihilator (J : Ideal A)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported
        ((pullbackTilde A).obj M) ↔
    ∃ n : ℕ, 0 < n ∧ J ^ n ≤ Module.annihilator A M := by
  rw [formallySupported_iff_exists_pow_le_annihilator]
  simp only [pow_le_annihilator_pullbackTilde_obj_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos _, (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩,
    fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩

/-- **Affine criterion for formal support.** For a finite module `M`, formal support of `M^Δ`
on `Spf (A ⧸ J)` is equivalent to containment of the support of `M` in `V(J)` in `Spec A`,
including primes that are not points of the formal spectrum. -/
@[simp]
theorem formallySupported_pullbackTilde_iff (J : Ideal A) (M : ModuleCat.{u} A)
    [Module.Finite A M] :
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported
        ((pullbackTilde A).obj M) ↔
    Module.support A M ⊆ PrimeSpectrum.zeroLocus (J : Set A) := by
  rw [formallySupported_pullbackTilde_iff_exists_pow_le_annihilator,
    Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  constructor
  · rintro ⟨n, _, hn⟩ a ha
    exact ⟨n, hn (Ideal.pow_mem_pow ha n)⟩
  · intro h
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
    exact ⟨n + 1, Nat.succ_pos _, (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩

/-- The affine support criterion for the coherent sheaf associated to a finite module. -/
theorem formallySupported_completedTilde_iff (J : Ideal A) (M : FGModuleCat.{u} A) :
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported
        ((completedTilde A).obj M).obj ↔
    Module.support A M ⊆ PrimeSpectrum.zeroLocus (J : Set A) := by
  rw [completedTilde_obj_obj, formallySupported_pullbackTilde_iff]

/-- The module associated to `A ⧸ I` is formally supported on `Spf (A ⧸ J)` exactly when
`V(I) ⊆ V(J)` in the ordinary spectrum. -/
theorem formallySupported_pullbackTilde_quotient_iff (J I : Ideal A) :
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported
        ((pullbackTilde A).obj (ModuleCat.of A (A ⧸ I))) ↔
    J.radical ≤ I.radical := by
  refine (formallySupported_pullbackTilde_iff J (ModuleCat.of A (A ⧸ I))).trans ?_
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient (I := I),
    PrimeSpectrum.zeroLocus_subset_zeroLocus_iff, Ideal.radical_le_radical_iff]

end Spf

namespace IdealSheafData

variable [IsNoetherianRing A]

/-- Formal support on `Spf (A ⧸ I)` implies formal support on `Spf (A ⧸ J)` for every module
sheaf exactly when `√J ≤ √I`. The coherent module associated to `A ⧸ I` alone detects this
inclusion. -/
@[simp]
theorem formallySupported_ker_ofSpfMap_quotientMk_le_formallySupported_iff (I J : Ideal A) :
    (ker (ofSpfMap (Ideal.Quotient.mk I)
      (QuotientRing.isOpenQuotientMap_mk I).continuous)).formallySupported ≤
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported ↔
    J.radical ≤ I.radical := by
  constructor
  · intro h
    exact (Spf.formallySupported_pullbackTilde_quotient_iff J I).mp
      (h _ ((Spf.formallySupported_pullbackTilde_quotient_iff I I).mpr le_rfl))
  · intro h
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (Ideal.radical_le_radical_iff.mp h) (IsNoetherian.noetherian _)
    have hle := (ker_ofSpfMap_quotientMk_le_ker_iff (J ^ n) I).mpr hn
    rw [ker_ofSpfMap_quotientMk_pow] at hle
    exact formallySupported_le_of_forall_exists_pow_le fun _ ↦
      ⟨⊤, trivial, n, fun _ _ ↦ (le_iff_sections (R := (ofSpf A).sheaf)).mp hle _⟩

/-- Ideals of a noetherian adic ring give the same formally supported subcategory if and
only if they have the same radical. -/
@[simp]
theorem formallySupported_ker_ofSpfMap_quotientMk_eq_formallySupported_iff (I J : Ideal A) :
    (ker (ofSpfMap (Ideal.Quotient.mk I)
      (QuotientRing.isOpenQuotientMap_mk I).continuous)).formallySupported =
    (ker (ofSpfMap (Ideal.Quotient.mk J)
      (QuotientRing.isOpenQuotientMap_mk J).continuous)).formallySupported ↔
    I.radical = J.radical := by
  simp only [le_antisymm_iff, formallySupported_ker_ofSpfMap_quotientMk_le_formallySupported_iff]
  exact and_comm

end IdealSheafData

end TauCeti.FormalScheme
