/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Quasi-compactness of the nonvanishing open immersion

The intersection with each compact open is the nonvanishing locus of the restricted
section. This gives a quasi-compact inclusion even when the scheme is not quasi-compact.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- The nonvanishing locus of a global section meets every compact open in a compact set. -/
theorem isCompact_inter_nonvanishingLocus {V : X.Opens} (hV : IsCompact (V : Set X))
    (s : Γ(M, ⊤)) : IsCompact ((V : Set X) ∩ M.nonvanishingLocus s) := by
  have h := isCompact_nonvanishingLocus hV
    (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)
  rwa [nonvanishingLocus_map, Opens.coe_inf] at h

/-- The inclusion of the nonvanishing locus of a global section is quasi-compact. -/
theorem quasiCompact_nonvanishingLocus_ι (s : Γ(M, ⊤)) :
    QuasiCompact (M.nonvanishingLocus s).ι := by
  rw [quasiCompact_iff]
  intro V hV hVc
  rw [(M.nonvanishingLocus s).ι.isOpenEmbedding.isInducing.isCompact_iff,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  exact isCompact_inter_nonvanishingLocus (V := ⟨V, hV⟩) hVc s

end AlgebraicGeometry.Scheme.Modules
