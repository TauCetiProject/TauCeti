/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.StableGeneralLinear
import TauCeti.AlgebraicGeometry.AffineScheme.Height

/-!
# Uniform homology stability over the affine opens of a scheme

Let `X` be a locally noetherian scheme of dimension at most `d`. For every affine open `V` of `X`
the ring `Γ(X, V)` is noetherian of Krull dimension at most `d`, so van der Kallen's homology
stability for `GL_n(Γ(X, V))` holds in a range which does not depend on `V`: the map
`H_b(GL_n(Γ(X, V)); k) → H_b(GL_∞(Γ(X, V)); k)` is bijective as soon as `n ≥ 2b + max 1 d`.

In particular, for `N ≥ 2q + max 1 d` the maps `GL_N(Γ(X, V)) → GL_∞(Γ(X, V))` induce isomorphisms
on homology in all degrees at most `q`, simultaneously for all affine opens `V`. This uniformity is
what allows stability to be sheafified: for `n ≥ 2b + max 1 d` the map from the presheaf
`V ↦ H_b(GL_n(Γ(X, V)); k)` to the presheaf `V ↦ H_b(GL_∞(Γ(X, V)); k)` is bijective on all affine
opens, hence on stalks.

## Main results

* `AlgebraicGeometry.IsAffineOpen.groupHomology_stableGeneralLinearGroup`: the comparison of
  `GL_n(Γ(X, V))` with `GL_∞(Γ(X, V))` in a range independent of the affine open `V`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 4.8 with `P = Q = ∅` (the comparison of `GL_n(R)` with `GL_∞(R)` for a ring `R`).
* H. Gillet and C. Soulé, *Filtrations on higher algebraic K-theory*, in *Algebraic K-theory*,
  Proc. Sympos. Pure Math. 67 (1999), 89–148, proof of Proposition 5.
-/

public section

open CategoryTheory Matrix TauCeti

universe u

namespace AlgebraicGeometry.IsAffineOpen

/-- **Homology stability, uniformly over the affine opens of a scheme.** Let `X` be a locally
noetherian scheme of dimension at most `d`. For every affine open `V` of `X`, the canonical
homomorphism `GL_n(Γ(X, V)) → GL_∞(Γ(X, V))` induces a map on `H_b(-; k)` which is onto for
`2b + max 1 d ≤ n + 1` and bijective for `2b + max 1 d ≤ n`. The bounds do not depend on `V`. The
coefficient map `φ` is the identity of `k`. -/
theorem groupHomology_stableGeneralLinearGroup {X : Scheme.{u}} [IsLocallyNoetherian X]
    {V : X.Opens} (hV : IsAffineOpen V) {k : Type u} [CommRing k] (d b n : ℕ)
    (hd : topologicalKrullDim X ≤ d)
    (φ : Rep.trivial k (GL (Fin n) Γ(X, V)) k ⟶ Rep.res (StableGeneralLinearGroup.of Γ(X, V) n)
      (Rep.trivial k (StableGeneralLinearGroup Γ(X, V)) k))
    (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b + max 1 d ≤ n + 1 →
      Function.Surjective (groupHomology.map (StableGeneralLinearGroup.of Γ(X, V) n) φ b)) ∧
    (2 * b + max 1 d ≤ n →
      Function.Bijective (groupHomology.map (StableGeneralLinearGroup.of Γ(X, V) n) φ b)) :=
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  groupHomology_stableGeneralLinearGroup_of_ringKrullDim_le Γ(X, V) d b n
    (hV.ringKrullDim_le_topologicalKrullDim.trans hd) φ hφ

end AlgebraicGeometry.IsAffineOpen
