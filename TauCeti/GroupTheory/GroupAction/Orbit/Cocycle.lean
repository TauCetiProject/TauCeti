/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# Two-cocycles on an orbit from a stabilizer cocycle

Let a group `G` act on a set `X`, and fix a point `o` of `X`. Let `t : X → G` satisfy
`t x • o = x` for every `x`. Let `C` be a two-cocycle on `X` with values in a
commutative group `U`, and let `b` solve the extension equation on the stabilizer of `o`.
Then the function `cocycleOnOrbit o t C b` satisfies the two-cocycle law at every point of `X`.

## Main definitions

* `TauCeti.Orbit.sectionDefect`: the element `(t (g • x))⁻¹ * g * t x` of `G`.
* `TauCeti.Orbit.cocycleOnOrbit`: the function on `G × X` built from `t`, `C` and `b`.

## Main results

* `TauCeti.Orbit.cocycleOnOrbit_apply`: the explicit formula for `cocycleOnOrbit`.
* `TauCeti.Orbit.cocycleOnOrbit_cocycle_law`: the two-cocycle law at every point of `X`.

## References

* No external source is cited. The statement follows from the two-cocycle law and the
  group axioms.
-/

public section

namespace TauCeti.Orbit

variable {G X U : Type*} [Group G] [MulAction G X] [CommGroup U] [MulDistribMulAction G U]

/-- The element `(t (g • x))⁻¹ * g * t x` of `G`, for a map `t : X → G`. -/
def sectionDefect (t : X → G) (g : G) (x : X) : G :=
  (t (g • x))⁻¹ * g * t x

/-- The explicit formula for `sectionDefect`. -/
@[simp]
theorem sectionDefect_apply (t : X → G) (g : G) (x : X) :
    sectionDefect t g x = (t (g • x))⁻¹ * g * t x := by
  -- The formula holds by definition. The body of `sectionDefect` is not exposed,
  -- so the unfolding uses `simp only` and not `rfl`.
  simp only [sectionDefect]

/-- The function on `G × X` built from a map `t : X → G`, a family `C` and a family `b`. -/
def cocycleOnOrbit (o : X) (t : X → G) (C : G → G → X → U) (b : G → U) (g : G) (x : X) :
    U :=
  C g (t x) o * (t (g • x) • b (sectionDefect t g x)) / C (t (g • x)) (sectionDefect t g x) o

/-- The explicit formula for `cocycleOnOrbit`. -/
@[simp]
theorem cocycleOnOrbit_apply (o : X) (t : X → G) (C : G → G → X → U) (b : G → U) (g : G)
    (x : X) :
    cocycleOnOrbit o t C b g x = C g (t x) o * (t (g • x) • b (sectionDefect t g x)) /
      C (t (g • x)) (sectionDefect t g x) o := by
  -- The formula holds by definition. The bodies of `cocycleOnOrbit` and `sectionDefect`
  -- are not exposed, so the unfolding uses `simp only` and not `rfl`.
  simp only [cocycleOnOrbit, sectionDefect]

/-- Let `t` send `o` to each point of `X`, let `C` satisfy the two-cocycle law on `X`, and let
`b` satisfy the extension equation on the stabilizer of `o`. Then `cocycleOnOrbit o t C b`
satisfies the two-cocycle law at every point of `X`. -/
theorem cocycleOnOrbit_cocycle_law (o : X) (t : X → G) (ht : ∀ x, t x • o = x)
    (C : G → G → X → U) (b : G → U)
    (hC : ∀ g h l x, C g h (l • x) * C (g * h) l x = (g • C h l x) * C g (h * l) x)
    (hb : ∀ g h : G, g • o = o → h • o = o → b g * (g • b h) = C g h o * b (g * h))
    (g h : G) (x : X) :
    cocycleOnOrbit o t C b g (h • x) * (g • cocycleOnOrbit o t C b h x) =
      C g h x * cocycleOnOrbit o t C b (g * h) x := by
  have rc (u v z : U) (e : u * z = v * z) : u = v := mul_right_cancel e
  have combine {A B Q D E F P H I J K L M : U} (e1 : A * B = Q * D) (e2 : E * F = P * D)
      (e3 : H * F = I * J) (e4 : K * L = I * M) :
      E * K / H * (Q * L / P) = A * (B * M / J) := by
    apply rc _ _ (H * P * J * F)
    calc
      _ = (E * K / H * H) * (Q * L / P * P) * J * F := by ac_rfl
      _ = E * K * (Q * L) * J * F := by rw [div_mul_cancel, div_mul_cancel]
      _ = (E * F) * Q * (K * L) * J := by ac_rfl
      _ = (P * D) * Q * (I * M) * J := by rw [e2, e4]
      _ = (Q * D) * M * (I * J) * P := by ac_rfl
      _ = (A * B) * M * (H * F) * P := by rw [← e1, ← e3]
      _ = A * (B * M / J * J) * (H * P * F) := by rw [div_mul_cancel]; ac_rfl
      _ = _ := by ac_rfl
  have tk (a : G) (z : X) : t (a • z) * sectionDefect t a z = a * t z := by
    simp [sectionDefect, ← mul_assoc]
  have stable (a : G) (z : X) : sectionDefect t a z • o = o := by
    calc
      _ = (t (a • z))⁻¹ • (a • (t z • o)) := by simp only [sectionDefect, mul_smul]
      _ = (t (a • z))⁻¹ • (t (a • z) • o) := by rw [ht z, ht]
      _ = o := inv_smul_smul _ _
  have lc (a p q : G) (e : a * p = a * q) : p = q := mul_left_cancel e
  have kpq : sectionDefect t (g * h) x = sectionDefect t g (h • x) * sectionDefect t h x := by
    apply lc (t ((g * h) • x))
    rw [tk, mul_smul, ← mul_assoc, tk, mul_assoc, mul_assoc, tk]
  have actDiv (u v : U) : g • (u / v) = (g • u) / (g • v) := by
    apply rc _ _ (g • v)
    rw [← smul_mul', div_mul_cancel, div_mul_cancel]
  have e1 := hC g h (t x) o
  rw [ht] at e1
  have e2 := hC g (t (h • x)) (sectionDefect t h x) o
  rw [stable, tk] at e2
  have e3 := hC (t (g • h • x)) (sectionDefect t g (h • x)) (sectionDefect t h x) o
  rw [stable, tk] at e3
  have e4 := congrArg (fun u : U => t (g • h • x) • u)
    (hb _ _ (stable g (h • x)) (stable h x))
  simp only [smul_mul'] at e4
  rw [← mul_smul (t (g • h • x)) (sectionDefect t g (h • x)) (b (sectionDefect t h x)),
    tk, mul_smul g (t (h • x)) (b (sectionDefect t h x))] at e4
  unfold cocycleOnOrbit
  rw [kpq, mul_smul g h x, actDiv, smul_mul']
  exact combine e1 e2 e3 e4

end TauCeti.Orbit
