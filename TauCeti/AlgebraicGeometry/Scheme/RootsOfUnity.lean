/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Zariski-local powers of cyclotomic roots

On a scheme where `n` is invertible, every global `n`-th root of unity agrees near each point
with a power of a given global root of the cyclotomic polynomial `Φ_n`
(`AlgebraicGeometry.Scheme.exists_opens_appTop_eq_pow_of_isRoot_cyclotomic`).
This supplies the Zariski-local power description used in Kummer theory (Stacks Project,
Section 59.28, tag 03PK).
-/

public section

open CategoryTheory Polynomial

universe u

namespace AlgebraicGeometry.Scheme

/-- On a scheme on which `n` is invertible, an `n`-th root of unity agrees near every point with
a power of a given root `z` of `Φ_n`. -/
theorem exists_opens_appTop_eq_pow_of_isRoot_cyclotomic {X : Scheme.{u}} {n : ℕ}
    [IsInvertibleOn n X] {z t : Γ(X, ⊤)} (hz : (cyclotomic n Γ(X, ⊤)).IsRoot z)
    (ht : t ^ n = 1) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ i : ℕ, V.ι.appTop t = V.ι.appTop z ^ i := by
  let g := (X.presheaf.germ ⊤ x (by simp)).hom
  have hn' := IsInvertibleOn.isUnit_stalk (n := n) x
  obtain ⟨i, -, h⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one_of_isLocalRing hn'
    (isPrimitiveRoot_of_isRoot_cyclotomic hn' (hz.map_cyclotomic g)) (u := g t)
    (by rw [← map_pow, ht, map_one])
  obtain ⟨W, hx, j, k, hW⟩ := X.presheaf.germ_eq x (by simp) (by simp) t (z ^ i)
    (by rw [map_pow]; exact h.symm)
  obtain rfl : j = k := Subsingleton.elim _ _
  let V : X.Opens := W
  refine ⟨V, hx, i, ?_⟩
  -- `V.ι.appTop` is restriction to `V.ι ''ᵁ ⊤ = V`, which factors through restriction along `j`.
  have key (a : Γ(X, ⊤)) :
      V.ι.appTop a = X.presheaf.map (homOfLE V.ι_image_top.le).op (X.presheaf.map j.op a) := by
    rw [Opens.ι_appTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [key, key, hW, map_pow, map_pow]
  -- The two sides differ only in how `W` is coerced to `X.Opens`.
  rfl

end AlgebraicGeometry.Scheme
