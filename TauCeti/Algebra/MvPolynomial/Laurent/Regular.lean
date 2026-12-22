/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic

import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# Regular elements in multivariable Laurent rings

Renaming variables of a multivariable Laurent polynomial along an injective map of index types
preserves and reflects regularity (`TauCeti.LaurentRing.isRegular_rename_iff`).
-/

public section

namespace TauCeti.LaurentRing

variable {R I J : Type*} [CommSemiring R]

/-- Renaming variables along an injection preserves and reflects regularity. -/
theorem isRegular_rename_iff {f : I → J} (hf : Function.Injective f) {p : LaurentRing R I} :
    IsRegular (rename f p) ↔ IsRegular p := by
  let g : (I →₀ ℤ) →+ (J →₀ ℤ) := Finsupp.mapDomain.addMonoidHom f
  have hg : Function.Injective g := fun a b hab ↦ Finsupp.mapDomain_injective hf (by
    simpa only [g, Finsupp.mapDomain.addMonoidHom_apply] using hab)
  have hcoe : (g : (I →₀ ℤ) → (J →₀ ℤ)) = Finsupp.mapDomain f :=
    funext (Finsupp.mapDomain.addMonoidHom_apply f)
  have heq : rename f p = _root_.AddMonoidAlgebra.mapDomainRingHom R g p := by
    rw [rename_apply, _root_.AddMonoidAlgebra.mapDomainRingHom_apply, hcoe]
  rw [heq]
  exact _root_.AddMonoidAlgebra.isRegular_mapDomainRingHom_iff g hg

end TauCeti.LaurentRing
