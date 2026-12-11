/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.RingTheory.Valuation.Ramification.Comap
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology

/-!
# Conjugation of `p`-adic places of algebraically closed extensions

Let `c : Ω' ≃+* Ω` be a ring isomorphism between algebraically closed normal extensions `Ω' / E'`
and `Ω / E`, and let `φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)` be intertwined with `c` in the sense that
`φ g (c x) = c (g x)` for all `g` and `x`. When a valuation subring of `Ω` is induced by an
embedding `e : Ω →+* PadicAlgCl p`, precomposing `e` with `c` intertwines
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` with
`ValuationSubring.decompositionSubgroupComap`
(`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`).

## Main results

* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`: compatibility of
  `decompositionSubgroupEquiv` with precomposition by a ring isomorphism `c : Ω' ≃+* Ω` intertwined
  with `φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)`.

## Provenance

Adapted and generalized from `New.GaloisRep.PadicPlaceEmbedding.inducesPlace_comp` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated for arbitrary algebraically closed normal
extensions `Ω' / E'` and `Ω / E` and ring isomorphisms `c : Ω' ≃+* Ω`.
-/

public section

open ValuationSubring

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] (E E' : Type*) {Ω Ω' : Type*}
  [Field E] [Field E'] [Field Ω] [Field Ω']
  [Algebra E Ω] [Algebra E' Ω'] [Normal E Ω] [Normal E' Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']

/-- For `g` in the decomposition group of `e ∘ c` over `E'`, `decompositionSubgroupEquiv` for
`e ∘ c` sends `g` to the image of `φ g` (read through `ValuationSubring.decompositionSubgroupComap`)
under `decompositionSubgroupEquiv` for `e`, whenever `φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)` satisfies
`φ g (c x) = c (g x)` for all `g` and `x`. -/
theorem decompositionSubgroupEquiv_comp_ringEquiv (e : Ω →+* PadicAlgCl p) (c : Ω' ≃+* Ω)
    {φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
    (g : ((PadicAlgCl.integerValuationSubring p).comap
      (e.comp (c : Ω' →+* Ω))).decompositionSubgroup E') :
    (decompositionSubgroupEquiv E' (e.comp (c : Ω' →+* Ω)) g :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      (decompositionSubgroupEquiv E e
        (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
          (MulEquiv.subgroupCongr
            (by rw [ValuationSubring.comap_comap]) g)) :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  have hsub :
      ((PadicAlgCl.integerValuationSubring p).comap (e.comp (c : Ω' →+* Ω))).decompositionSubgroup
          E' =
        (((PadicAlgCl.integerValuationSubring p).comap e).comap
          (c : Ω' →+* Ω)).decompositionSubgroup E' := by
    rw [ValuationSubring.comap_comap]
  refine AlgEquiv.ext fun y ↦ isClosed_property
    (RingHom.denseRange_padicAlgCl (e.comp (c : Ω' →+* Ω)))
    (isClosed_eq (AlgEquiv.continuous_padicAlgCl _) (AlgEquiv.continuous_padicAlgCl _))
    (fun x ↦ ?_) y
  have h1 := decompositionSubgroupEquiv_apply_apply E' (e.comp (c : Ω' →+* Ω)) g x
  have h2 := decompositionSubgroupEquiv_apply_apply E e
    (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
      (MulEquiv.subgroupCongr hsub g)) (c x)
  rw [ValuationSubring.coe_decompositionSubgroupComap] at h2
  have h3 : (e.comp (c : Ω' →+* Ω)) (g.val x) = e (φ g.val (c x)) := by
    simp [RingHom.comp_apply, hφ]
  exact h1.trans (h3.trans h2.symm)

end TauCeti.PadicAlgCl
