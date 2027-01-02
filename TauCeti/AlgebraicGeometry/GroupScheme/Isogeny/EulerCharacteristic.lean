/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Pushforward
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Euler characteristics of pullbacks along isogenies

Let `f : G ⟶ H` be an isogeny of degree `n` of group schemes over a field `k`, with `H` proper. Then
`χ(G, f^* M) = n · χ(H, M)` for every coherent `𝒪_H`-module `M`. This is the case of the formula for
finite flat morphisms in `TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteFlat` in
which `f^* f_* 𝒪_G` is free because of the isomorphism `G ×_H G ≅ G × ker f`.

## Main declarations

* `TauCeti.GroupScheme.IsogenyOfDegree.twistedEulerChar_pullback`: the Euler characteristic of a
  pullback along an isogeny.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2.
-/

public section

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- **Euler characteristics and isogenies.** Let `f : G ⟶ H` be an isogeny of degree `n` of group
schemes over a field `k`, with `H` proper. Then `χ(G, f^* (M ⊗ c)) = n · χ(H, M ⊗ c)` for every
coherent `𝒪_H`-module `M` and every line-bundle class `c` on `H`. -/
theorem IsogenyOfDegree.twistedEulerChar_pullback {k : Type u} [Field k]
    {G H : Grp (Over (Spec (.of k)))} {f : G ⟶ H} {n : ℕ} (hf : IsogenyOfDegree f n)
    [IsProper H.X.hom] (M : H.X.left.Modules) [M.IsFinitePresentation]
    (c : LineBundleClass H.X.left) :
    let _ : G.X.left.Over (Spec (.of k)) := ⟨G.X.hom⟩
    let _ : H.X.left.Over (Spec (.of k)) := ⟨H.X.hom⟩
    Scheme.Modules.twistedEulerChar k ((Scheme.Modules.pullback f.hom.hom.left).obj M)
        (LineBundleClass.pullback f.hom.hom.left c) =
      n * Scheme.Modules.twistedEulerChar k M c := by
  let _ : G.X.left.Over (Spec (.of k)) := ⟨G.X.hom⟩
  let _ : H.X.left.Over (Spec (.of k)) := ⟨H.X.hom⟩
  dsimp only
  -- `X ↘ Spec k` is by definition the structure morphism given by the local instances.
  have : IsProper (H.X.left ↘ Spec (.of k)) := ‹IsProper H.X.hom›
  have : f.hom.hom.left.IsOver (Spec (.of k)) := ⟨Over.w f.hom.hom⟩
  have := hf.isIsogeny.isFinite
  have := hf.isIsogeny.flat
  have : IsLocallyNoetherian H.X.left :=
    (isNoetherian_of_finiteType H.X.hom).toIsLocallyNoetherian
  obtain ⟨e⟩ := nonempty_pullback_pushforward_unit_iso_free f hf.degree_eq
  exact f.hom.hom.left.twistedEulerChar_pullback_of_pullback_pushforward_unit_iso_free k
    hf.finrank_eq e M c

end TauCeti.GroupScheme
