/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

/-!
# The split-torus pair of a character of `SO₂`

The special orthogonal group of a hyperbolic plane is a split torus of rank one. A hyperbolic pair
`u, v` (isotropic vectors with `polar Q u v = 1`) identifies it with `GL₁`: the unit `t` acts by
`diag(t, t⁻¹)` (`TauCeti.QuadraticMap.hyperbolicPairSpecialTorus`), that is by `t` on the isotropic
line of `u`; on the standard hyperbolic plane over a ring in which two is invertible, every element
of `SO₂` is of this form (`TauCeti.hyperbolicTorusEquiv`). Through this identification a
character `μ` of `SO₂` becomes the character `μ ∘ τ` of the units, and its *split-torus pair* is
the unordered pair `{μ ∘ τ, (μ ∘ τ)⁻¹}`: these are the eigencharacters of the standard transfer of
`μ` to `GL₂`, since the standard representation of the dual group `SO₂(ℂ)` has the weights `1` and
`-1`. Their product is trivial, the determinant rule for the standard transfer of a special
orthogonal group.

The identification depends on the choice of the isotropic line: swapping `u` and `v` replaces
`μ ∘ τ` by its inverse. The pair, being unordered, does not depend on any choice: over a field,
every hyperbolic pair of the plane gives the same pair.

## Main definitions

* `TauCeti.QuadraticMap.specialOrthogonalSplitTorusPair`: the pair `{μ ∘ τ, (μ ∘ τ)⁻¹}` of a
  character `μ` of `SO(Q)`.

## Main results

* `TauCeti.QuadraticMap.prod_specialOrthogonalSplitTorusPair`: the product of the pair is trivial.
* `TauCeti.QuadraticMap.specialOrthogonalSplitTorusPair_swap`,
  `TauCeti.QuadraticMap.specialOrthogonalSplitTorusPair_smul`: the pair does not change when the
  hyperbolic pair is swapped or rescaled.
* `TauCeti.QuadraticMap.specialOrthogonalSplitTorusPair_eq_of_finrank_eq_two`: on a hyperbolic
  plane over a field, the pair does not depend on the hyperbolic pair.

## References

* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1, p. 7, and §3.2.
-/

public section

open _root_.QuadraticMap (polar polar_comm)

namespace TauCeti.QuadraticMap

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommGroup G]
  {Q : QuadraticForm R M} {u v : M}

/-- **The split-torus pair of a character of `SO₂`.** For a hyperbolic pair `u, v` with torus
`τ : t ↦ diag(t, t⁻¹)` and a character `μ` of `SO(Q)`, the unordered pair `{μ ∘ τ, (μ ∘ τ)⁻¹}` of
characters of the units. -/
noncomputable def specialOrthogonalSplitTorusPair (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (μ : specialOrthogonalGroup Q →* G) : Multiset (Rˣ →* G) :=
  {μ.comp (hyperbolicPairSpecialTorus Q hu hv huv),
    (μ.comp (hyperbolicPairSpecialTorus Q hu hv huv))⁻¹}

/-- The split-torus pair of `μ` is `{μ ∘ τ, (μ ∘ τ)⁻¹}`. -/
theorem specialOrthogonalSplitTorusPair_def (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (μ : specialOrthogonalGroup Q →* G) :
    specialOrthogonalSplitTorusPair hu hv huv μ =
      {μ.comp (hyperbolicPairSpecialTorus Q hu hv huv),
        (μ.comp (hyperbolicPairSpecialTorus Q hu hv huv))⁻¹} :=
  (rfl)

/-- **The product of the split-torus pair of a character of `SO₂` is trivial.** -/
@[simp]
theorem prod_specialOrthogonalSplitTorusPair (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (μ : specialOrthogonalGroup Q →* G) :
    (specialOrthogonalSplitTorusPair hu hv huv μ).prod = 1 := by
  rw [specialOrthogonalSplitTorusPair_def, Multiset.prod_pair, mul_inv_cancel]

/-- **The split-torus pair of a character of `SO₂` does not depend on the order of the
hyperbolic pair**: swapping `u` and `v` inverts the identification of `SO₂` with `GL₁`, which
exchanges the two characters of the pair. -/
theorem specialOrthogonalSplitTorusPair_swap (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (hvu : polar Q v u = 1) (μ : specialOrthogonalGroup Q →* G) :
    specialOrthogonalSplitTorusPair hv hu hvu μ = specialOrthogonalSplitTorusPair hu hv huv μ := by
  have h : μ.comp (hyperbolicPairSpecialTorus Q hv hu hvu) =
      (μ.comp (hyperbolicPairSpecialTorus Q hu hv huv))⁻¹ :=
    MonoidHom.ext fun t => by simp [hyperbolicPairSpecialTorus_swap hu hv huv hvu]
  rw [specialOrthogonalSplitTorusPair_def, specialOrthogonalSplitTorusPair_def, h, inv_inv,
    Multiset.pair_comm]

/-- The split-torus pair of a character of `SO₂` does not change when the hyperbolic pair `u, v`
is rescaled to `a u, a⁻¹ v`. -/
theorem specialOrthogonalSplitTorusPair_smul (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (a : Rˣ) (hu' : Q ((a : R) • u) = 0)
    (hv' : Q (((a⁻¹ : Rˣ) : R) • v) = 0) (huv' : polar Q ((a : R) • u) (((a⁻¹ : Rˣ) : R) • v) = 1)
    (μ : specialOrthogonalGroup Q →* G) :
    specialOrthogonalSplitTorusPair hu' hv' huv' μ =
      specialOrthogonalSplitTorusPair hu hv huv μ := by
  rw [specialOrthogonalSplitTorusPair_def, specialOrthogonalSplitTorusPair_def,
    hyperbolicPairSpecialTorus_smul hu hv huv a hu' hv' huv']

/-- **The split-torus pair of a character of `SO₂` is intrinsic**: on a hyperbolic plane over a
field, in every characteristic, any two hyperbolic pairs give the same pair. -/
theorem specialOrthogonalSplitTorusPair_eq_of_finrank_eq_two {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hV : Module.finrank K V = 2)
    {u v u' v' : V} (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1) (hu' : Q u' = 0)
    (hv' : Q v' = 0) (huv' : polar Q u' v' = 1) (μ : specialOrthogonalGroup Q →* G) :
    specialOrthogonalSplitTorusPair hu' hv' huv' μ =
      specialOrthogonalSplitTorusPair hu hv huv μ := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    QuadraticForm.exists_eq_smul_of_polar_eq_one hV hu hv huv hu' hv' huv'
  · exact specialOrthogonalSplitTorusPair_smul hu hv huv a hu' hv' huv' μ
  · rw [specialOrthogonalSplitTorusPair_smul hv hu (by rwa [polar_comm]) a hu' hv' huv' μ,
      specialOrthogonalSplitTorusPair_swap hu hv huv]

end TauCeti.QuadraticMap
