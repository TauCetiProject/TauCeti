/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
public import TauCeti.LowDimTopology.Heegaard.Twisted.Basic

/-!
# Coherent sign systems on the domains of a Heegaard diagram

Over the integers, the Heegaard Floer differential counts holomorphic disks with signs, and the
signs come from an orientation system: a choice of orientation of the determinant line of every
Whitney disk, compatible with juxtaposition. Two orientation systems `o` and `o'` differ by a sign
`s(φ) = ±1` for every Whitney disk `φ`, with `o'(φ) = s(φ) o(φ)`, and compatibility of both with
juxtaposition says that `s` is multiplicative: `s(φ * ψ) = s(φ) s(ψ)`. So the orientation systems
form a torsor under the group of such multiplicative signs, and the classification of orientation
systems up to equivalence is a statement about this group (Ozsváth–Szabó). This file develops that
group for the abstract region incidence data `TauCeti.HeegaardRegionSystem`, with domains in place
of Whitney disks, for the domains avoiding the basepoints, which are the ones the hat differential
counts.

* **Coherent sign systems.** A coherent sign system (`TauCeti.HeegaardRegionSystem.CoherentSigns`)
  assigns a sign `s(x, y, D) ∈ ℤˣ` to every domain `D` from a generator `x` to a generator `y`
  avoiding the basepoints, multiplicatively under juxtaposition:
  `s(x, w, D + E) = s(x, y, D) s(y, w, E)`. Its value on any other triple is `1`, so that a system
  is determined by its values on domains (`CoherentSigns.ext_of_forall`). The zero domain has sign
  `1` and reversing a domain keeps its sign (`CoherentSigns.sign_zero`, `CoherentSigns.sign_neg`).
  Pointwise multiplication makes the coherent sign systems a commutative group.
* **Gauge transformations.** A sign `g(x)` on each generator gives the coherent sign system
  `s(x, y, D) = g(x) g(y)` (`TauCeti.HeegaardRegionSystem.coboundary`). Multiplying by it is the
  change of the orientation of the generators: two orientation systems are equivalent when they
  differ by such a system.
* **Characters.** A periodic domain `P` is a domain from every generator to itself, so a coherent
  sign system restricts at each generator `x` to an additive character `P ↦ s(x, x, P)` of the
  periodic domains with values in `ℤˣ` (`CoherentSigns.character`). It is the same at two
  generators joined by a domain avoiding the basepoints
  (`CoherentSigns.character_eq_of_isDomainBetween`) and is trivial on gauge transformations
  (`CoherentSigns.character_coboundary`).

**Classification.** A coherent sign system is a gauge transformation exactly when all of its
characters are trivial (`CoherentSigns.mem_range_coboundary_iff`): if they are, then for reference
domains `D_x` from the reference generator `x₀` of each class to `x`
(`TauCeti.HeegaardRegionSystem.ReferenceDomains`), the label `D_x + D - D_y` of a domain `D` from
`x` to `y` is periodic, so `s(x, y, D) = s(x₀, x, D_x) s(x₀, y, D_y)`. Conversely every character
`ψ` occurs: `s(x, y, D) = ψ(D_x + D - D_y)` is a coherent sign system with character `ψ` at every
generator (`CoherentSigns.ofCharacter`). So when every two generators are joined by a domain
avoiding the basepoints, the coherent sign systems up to gauge transformations are the characters
of the periodic domains with values in `ℤˣ` (`CoherentSigns.quotientRangeCoboundaryEquiv`). On a
geometric singly pointed diagram of `Y` the periodic domains are `H₂(Y; ℤ) ≅ ℤ^{b₁(Y)}`, which gives
the `2^{b₁(Y)}` equivalence classes of orientation systems of Ozsváth and Szabó. The isomorphism of
the periodic domains with `H₂(Y; ℤ)` is proved in
`TauCeti.LowDimTopology.Heegaard.AttachingCurve.PeriodicDomains` for a region system with one
basepoint drawn on the surface of a Heegaard splitting of `Y`, when the surface is decomposed into
the regions, every curve meets the other family, and the curves have the homology classes of the
attaching curves. Obtaining such a drawing and its regions from a geometric diagram is not
formalized, and neither is the comparison with orientation systems on Whitney disks.

**Signed counts.** For a sign `ε(x, y, D) ∈ ℤˣ` on domains, standing for the signs of the counted
disks in a reference orientation system, the signed hat coefficient
`TauCeti.HeegaardRegionSystem.signedHatCoefficient` is `∑_D ε(x, y, D)` over the domains counted by
the hat differential, and the signed hat differential
`TauCeti.HeegaardRegionSystem.signedHatDifferential` is the `ℤ`-linear map with these
coefficients. Changing the orientation system by a coherent sign system `s` replaces `ε` by
`ε s`. Reducing modulo two forgets the signs and gives the hat differential
(`intCast_signedHatCoefficient`, `mapRange_intCast_signedHatDifferential`). Changing the signs by
a gauge transformation conjugates the signed differential by the diagonal isomorphism
`x ↦ g(x) x` (`Finsupp.signEquiv`, `signedHatDifferential_mul_coboundary`), so whether it squares
to zero, and its homology, depend on the coherent sign system only through its characters
(`exists_signedHatDifferential_mul_eq_conj`). No sign `ε` for which the signed differential squares
to zero is constructed here: on a genuine diagram it comes from the orientations of the moduli
spaces of holomorphic disks, which are not formalized. As for the hat differential, domains are
counted in place of holomorphic disks.

Ozsváth and Szabó define orientation systems on all Whitney disks, including those through the
basepoints and the class of the whole surface. Only the domains avoiding the basepoints are treated
here; the coherent sign systems through the basepoints, and their comparison with those here, are in
`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.CoherentSigns`: the coherent sign systems on the domains avoiding
  the basepoints, a commutative group.
* `TauCeti.HeegaardRegionSystem.coboundary`: the gauge transformation of a sign on each generator.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.character`: the character of a coherent sign system
  on the periodic domains at a generator.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.ofCharacter`: the coherent sign system of a
  character, for reference domains.
* `TauCeti.HeegaardRegionSystem.signedHatCoefficient`,
  `TauCeti.HeegaardRegionSystem.signedHatDifferential`: the signed hat coefficient and
  differential.

## Main results

* `TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_iff`: a coherent sign system is
  a gauge transformation exactly when its characters are trivial.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.exists_eq_mul_coboundary`: two coherent sign systems
  with the same characters differ by a gauge transformation.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.character_ofCharacter`: every character occurs.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryEquiv`: when the generators
  are joined by domains avoiding the basepoints, the coherent sign systems modulo gauge
  transformations are the characters of the periodic domains.
* `TauCeti.HeegaardRegionSystem.mapRange_intCast_signedHatDifferential`: the signed hat
  differential reduces modulo two to the hat differential.
* `TauCeti.HeegaardRegionSystem.signedHatDifferential_mul_coboundary`: a gauge transformation
  conjugates the signed hat differential by the diagonal isomorphism.
* `TauCeti.HeegaardRegionSystem.exists_signedHatDifferential_mul_eq_conj`: coherent sign systems
  with the same characters give conjugate signed hat differentials.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems,
  their equivalence by changes of the orientations of the generators, and their classification
  through the periodic classes).
* C. Manolescu, P. Ozsváth, Z. Szabó and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), §4 (the same gauge equivalence for the sign assignments of grid
  diagrams, `TauCeti.GridSignAssignment.gauge`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section CoherentSigns

/-- The juxtaposition of two domains with multiplicity zero at every basepoint has multiplicity zero
at every basepoint. -/
private theorem add_apply_basepoint_eq_zero {D E : Region → ℤ} (hD : ∀ z, D (H.basepoint z) = 0)
    (hE : ∀ z, E (H.basepoint z) = 0) (z : Basepoint) : (D + E) (H.basepoint z) = 0 := by
  rw [Pi.add_apply, hD z, hE z, add_zero]

variable (H) in
/-- A **coherent sign system** on the domains of a Heegaard diagram avoiding the basepoints: a sign
`s(x, y, D) ∈ ℤˣ` for every domain `D` from `x` to `y` with multiplicity zero at every basepoint,
multiplicative under juxtaposition. These are the changes of orientation systems over the domains
counted by the hat differential. The sign of any other triple is `1`, so that the system carries no
data beyond its values on domains (`CoherentSigns.ext_of_forall`). -/
@[ext]
structure CoherentSigns where
  /-- The sign of the domain `D` from `x` to `y`. -/
  sign : H.Generator → H.Generator → (Region → ℤ) → ℤˣ
  /-- The sign of a juxtaposition of two domains is the product of their signs. -/
  sign_add {x y w : H.Generator} {D E : Region → ℤ} : H.IsDomainBetween x y D →
    (∀ z, D (H.basepoint z) = 0) → H.IsDomainBetween y w E → (∀ z, E (H.basepoint z) = 0) →
    sign x w (D + E) = sign x y D * sign y w E
  /-- The sign of a triple which is not a domain avoiding the basepoints is `1`. -/
  sign_eq_one {x y : H.Generator} {D : Region → ℤ} :
    ¬(H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0) → sign x y D = 1

namespace CoherentSigns

variable (s t : H.CoherentSigns) {x y w : H.Generator} {D E : Region → ℤ}

/-- Two coherent sign systems agreeing on the domains avoiding the basepoints are equal. -/
theorem ext_of_forall {s t : H.CoherentSigns}
    (h : ∀ x y D, H.IsDomainBetween x y D → (∀ z, D (H.basepoint z) = 0) →
      s.sign x y D = t.sign x y D) : s = t := by
  refine CoherentSigns.ext (funext fun x => funext fun y => funext fun D => ?_)
  by_cases hD : H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0
  · exact h x y D hD.1 hD.2
  · rw [s.sign_eq_one hD, t.sign_eq_one hD]

/-- The zero domain has sign `1`. -/
@[simp]
theorem sign_zero (x : H.Generator) : s.sign x x 0 = 1 := by
  have h := s.sign_add (isDomainBetween_zero x) (fun _ => rfl) (isDomainBetween_zero x)
    (fun _ => rfl)
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- Reversing a domain keeps its sign: `s(y, x, -D) = s(x, y, D)`, since the two signs multiply to
the sign `1` of the zero domain. -/
theorem sign_neg (hD : H.IsDomainBetween x y D) (hz : ∀ z, D (H.basepoint z) = 0) :
    s.sign y x (-D) = s.sign x y D := by
  have h := s.sign_add hD hz hD.neg (fun z => by simp [hz z])
  rw [add_neg_cancel, sign_zero] at h
  rw [eq_inv_of_mul_eq_one_right h.symm, inv_eq_of_mul_eq_one_right (Int.units_mul_self _)]

instance : Mul H.CoherentSigns where
  mul s t :=
    { sign := s.sign * t.sign
      sign_add hD hz hE hz' := by
        simp only [Pi.mul_apply, s.sign_add hD hz hE hz', t.sign_add hD hz hE hz']
        exact mul_mul_mul_comm _ _ _ _
      sign_eq_one h := by simp only [Pi.mul_apply, s.sign_eq_one h, t.sign_eq_one h, mul_one] }

instance : One H.CoherentSigns where
  one :=
    { sign := 1
      sign_add _ _ _ _ := by simp
      sign_eq_one _ := rfl }

instance : Inv H.CoherentSigns where
  inv s :=
    { sign := s.sign⁻¹
      sign_add hD hz hE hz' := by simp only [Pi.inv_apply, s.sign_add hD hz hE hz', mul_inv]
      sign_eq_one h := by simp only [Pi.inv_apply, s.sign_eq_one h, inv_one] }

@[simp]
theorem sign_mul : (s * t).sign = s.sign * t.sign :=
  (rfl)

@[simp]
theorem sign_one : (1 : H.CoherentSigns).sign = 1 :=
  (rfl)

@[simp]
theorem sign_inv : s⁻¹.sign = s.sign⁻¹ :=
  (rfl)

/-- The coherent sign systems form a commutative group under pointwise multiplication. -/
instance : CommGroup H.CoherentSigns where
  mul_assoc s t u := CoherentSigns.ext (by simp only [sign_mul, mul_assoc])
  one_mul s := CoherentSigns.ext (by simp only [sign_mul, sign_one, one_mul])
  mul_one s := CoherentSigns.ext (by simp only [sign_mul, sign_one, mul_one])
  inv_mul_cancel s := CoherentSigns.ext (by simp only [sign_mul, sign_inv, sign_one,
    inv_mul_cancel])
  mul_comm s t := CoherentSigns.ext (by simp only [sign_mul, mul_comm])

end CoherentSigns

open Classical in
variable (H) in
/-- The **gauge transformation** of a sign `g(x) ∈ ℤˣ` on each generator: the coherent sign system
`s(x, y, D) = g(x) g(y)` on the domains avoiding the basepoints. Multiplying an orientation system
by it changes the orientations of the generators by `g`. -/
noncomputable def coboundary : (H.Generator → ℤˣ) →* H.CoherentSigns where
  toFun g :=
    { sign x y D := if H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0 then g x * g y else 1
      sign_add {x y w D E} hD hz hE hz' := by
        rw [ite_eq_left ⟨hD.add hE, add_apply_basepoint_eq_zero hz hz'⟩, ite_eq_left ⟨hD, hz⟩,
          ite_eq_left ⟨hE, hz'⟩, mul_assoc, ← mul_assoc (g y), Int.units_mul_self, one_mul]
      sign_eq_one h := ite_eq_right h }
  map_one' := CoherentSigns.ext (funext fun x => funext fun y => funext fun D => by simp)
  map_mul' g h := CoherentSigns.ext_of_forall fun x y D hD hz => by
    simp only [CoherentSigns.sign_mul, Pi.mul_apply, ite_eq_left (And.intro hD hz)]
    exact mul_mul_mul_comm _ _ _ _

open Classical in
theorem sign_coboundary (g : H.Generator → ℤˣ) (x y : H.Generator) (D : Region → ℤ) :
    (coboundary H g).sign x y D =
      if H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0 then g x * g y else 1 :=
  (rfl)

/-- The gauge transformation of `g` gives the sign `g(x) g(y)` to every domain from `x` to `y`
avoiding the basepoints. -/
theorem sign_coboundary_of_isDomainBetween (g : H.Generator → ℤˣ) {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) (hz : ∀ z, D (H.basepoint z) = 0) :
    (coboundary H g).sign x y D = g x * g y := by
  rw [sign_coboundary, ite_eq_left ⟨hD, hz⟩]

/-- The gauge transformation of `g` gives the sign `g(x) g(x) = 1` to every domain from `x` to
itself. -/
@[simp]
theorem sign_coboundary_self (g : H.Generator → ℤˣ) (x : H.Generator) (D : Region → ℤ) :
    (coboundary H g).sign x x D = 1 := by
  rw [sign_coboundary]
  split_ifs <;> simp

namespace CoherentSigns

variable {s t : H.CoherentSigns} {x y : H.Generator} {D : Region → ℤ}

/-- The **character** of coherent sign systems at the generator `x`: the restriction of a system
to the periodic domains, which are the domains from `x` to itself avoiding the basepoints. It is an
additive character of the periodic domains with values in `ℤˣ`. -/
def character (x : H.Generator) : H.CoherentSigns →* AddChar H.periodicDomains ℤˣ where
  toFun s :=
    { toFun P := s.sign x x P
      map_zero_eq_one' := s.sign_zero x
      map_add_eq_mul' P Q :=
        s.sign_add (isDomainBetween_of_mem_periodicDomains P.property x)
          (basepoint_eq_zero_of_mem_periodicDomains P.property)
          (isDomainBetween_of_mem_periodicDomains Q.property x)
          (basepoint_eq_zero_of_mem_periodicDomains Q.property) }
  map_one' := AddChar.ext _ _ fun _ => rfl
  map_mul' _ _ := AddChar.ext _ _ fun _ => rfl

@[simp]
theorem character_apply (x : H.Generator) (s : H.CoherentSigns) (P : H.periodicDomains) :
    character x s P = s.sign x x P :=
  (rfl)

/-- Gauge transformations have trivial characters: a periodic domain starts and ends at the same
generator, so its sign `g(x) g(x)` is `1`. -/
@[simp]
theorem character_coboundary (x : H.Generator) (g : H.Generator → ℤˣ) :
    character x (coboundary H g) = 1 := by
  refine AddChar.ext _ _ fun P => ?_
  rw [character_apply, sign_coboundary_of_isDomainBetween g
    (isDomainBetween_of_mem_periodicDomains P.property x)
    (basepoint_eq_zero_of_mem_periodicDomains P.property), Int.units_mul_self, one_apply]

/-- The characters at two generators joined by a domain avoiding the basepoints agree: for a
periodic domain `P` and a domain `D` from `x` to `y`, the domain `P + D = D + P` from `x` to `y`
has sign `s(x, x, P) s(x, y, D) = s(x, y, D) s(y, y, P)`. -/
theorem character_eq_of_isDomainBetween (s : H.CoherentSigns) (hD : H.IsDomainBetween x y D)
    (hz : ∀ z, D (H.basepoint z) = 0) : character x s = character y s := by
  refine AddChar.ext _ _ fun P => ?_
  have hP := basepoint_eq_zero_of_mem_periodicDomains P.property
  have h₁ := s.sign_add (isDomainBetween_of_mem_periodicDomains P.property x) hP hD hz
  have h₂ := s.sign_add hD hz (isDomainBetween_of_mem_periodicDomains P.property y) hP
  rw [add_comm D] at h₂
  have h := h₁.symm.trans h₂
  rw [mul_comm] at h
  simpa only [character_apply] using mul_left_cancel h

/-- The sign at `x` of a combination `∑ᵢ cᵢ Pᵢ` of periodic domains is `∏ᵢ s(x, x, Pᵢ)^{cᵢ}`,
since the sign at `x` of a periodic domain is the value of the character at `x`. -/
theorem sign_sum_zsmul (s : H.CoherentSigns) (x : H.Generator) {ι : Type*} (t : Finset ι)
    (c : ι → ℤ) {P : ι → Region → ℤ} (hP : ∀ i, P i ∈ H.periodicDomains) :
    s.sign x x (∑ i ∈ t, c i • P i) = ∏ i ∈ t, s.sign x x (P i) ^ c i := by
  classical
  -- The same statement for the character at `x`, an additive character of the periodic domains.
  have h : character x s (∑ i ∈ t, c i • ⟨P i, hP i⟩) =
      ∏ i ∈ t, character x s ⟨P i, hP i⟩ ^ c i := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul,
        AddChar.map_zsmul_eq_zpow, ih]
  simpa using h

/-- A coherent sign system with trivial characters at every generator is a gauge transformation:
for reference domains `D_x` from the reference generator `x₀` of each class to `x`, it is the
gauge transformation of `x ↦ s(x₀, x, D_x)`. -/
theorem exists_eq_coboundary_of_character_eq_one (h : ∀ x, character x s = 1) :
    ∃ g, s = coboundary H g := by
  obtain ⟨r⟩ := (inferInstance : Nonempty H.ReferenceDomains)
  refine ⟨fun x => s.sign (r.base x) x (r.domain x), ext_of_forall fun x y D hD hz => ?_⟩
  rw [sign_coboundary_of_isDomainBetween _ hD hz]
  have hb := r.base_eq_base hD hz
  have hl := ReferenceDomains.label_mem_periodicDomains (r := r) hD hz
  have hy : H.IsDomainBetween (r.base x) y (r.domain y) := hb ▸ r.isDomainBetween_domain y
  -- The domain `D_x + D` from `x₀` to `y` is the label of `D` followed by `D_y`.
  have h₁ := s.sign_add (r.isDomainBetween_domain x) (r.domain_basepoint x) hD hz
  have h₂ := s.sign_add (isDomainBetween_of_mem_periodicDomains hl _)
    (basepoint_eq_zero_of_mem_periodicDomains hl) hy (r.domain_basepoint y)
  have h₃ : s.sign (r.base x) (r.base x) (r.label x y D) = 1 := by
    simpa using congr($(h (r.base x)) ⟨_, hl⟩)
  rw [h₃, one_mul, ReferenceDomains.label_def, sub_add_cancel, h₁] at h₂
  rw [← hb, ← h₂, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Coherent sign systems up to gauge.** A coherent sign system is a gauge transformation exactly
when its characters at all generators are trivial. -/
theorem mem_range_coboundary_iff : s ∈ (coboundary H).range ↔ ∀ x, character x s = 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨g, rfl⟩ x
    exact character_coboundary x g
  · obtain ⟨g, rfl⟩ := exists_eq_coboundary_of_character_eq_one h
    exact ⟨g, rfl⟩

/-- Two coherent sign systems with the same characters at all generators differ by a gauge
transformation. -/
theorem exists_eq_mul_coboundary (h : ∀ x, character x s = character x t) :
    ∃ g, t = s * coboundary H g := by
  obtain ⟨g, hg⟩ := exists_eq_coboundary_of_character_eq_one (s := s⁻¹ * t) fun x => by
    rw [map_mul, map_inv, h x, inv_mul_cancel]
  exact ⟨g, by rw [← hg, mul_inv_cancel_left]⟩

open Classical in
/-- The **coherent sign system of a character** `ψ` of the periodic domains, for reference domains
`D_x`: the sign `ψ(D_x + D - D_y)` of a domain `D` from `x` to `y` avoiding the basepoints, whose
label `D_x + D - D_y` is periodic. Its character at every generator is `ψ`
(`character_ofCharacter`). -/
noncomputable def ofCharacter (r : H.ReferenceDomains) (ψ : AddChar H.periodicDomains ℤˣ) :
    H.CoherentSigns where
  sign x y D := if h : H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0 then
    ψ ⟨r.label x y D, ReferenceDomains.label_mem_periodicDomains (r := r) h.1 h.2⟩ else 1
  sign_add {x y w D E} hD hz hE hz' := by
    rw [dite_eq_left ⟨hD.add hE, add_apply_basepoint_eq_zero hz hz'⟩, dite_eq_left ⟨hD, hz⟩,
      dite_eq_left ⟨hE, hz'⟩, ← AddChar.map_add_eq_mul]
    congr 1
    exact Subtype.ext ReferenceDomains.label_add.symm
  sign_eq_one h := dite_eq_right h

/-- The sign of a domain avoiding the basepoints in the coherent sign system of a character is the
value of the character on its label. -/
theorem sign_ofCharacter_of_isDomainBetween (r : H.ReferenceDomains)
    (ψ : AddChar H.periodicDomains ℤˣ) (hD : H.IsDomainBetween x y D)
    (hz : ∀ z, D (H.basepoint z) = 0) :
    (ofCharacter r ψ).sign x y D =
      ψ ⟨r.label x y D, ReferenceDomains.label_mem_periodicDomains (r := r) hD hz⟩ :=
  dite_eq_left ⟨hD, hz⟩

/-- The coherent sign system of a character `ψ` has character `ψ` at every generator, since a
periodic domain is its own label. -/
@[simp]
theorem character_ofCharacter (r : H.ReferenceDomains) (ψ : AddChar H.periodicDomains ℤˣ)
    (x : H.Generator) : character x (ofCharacter r ψ) = ψ := by
  refine AddChar.ext _ _ fun P => ?_
  rw [character_apply, sign_ofCharacter_of_isDomainBetween r ψ
    (isDomainBetween_of_mem_periodicDomains P.property x)
    (basepoint_eq_zero_of_mem_periodicDomains P.property)]
  congr 1
  exact Subtype.ext ReferenceDomains.label_self

/-- Every character of the periodic domains with values in `ℤˣ` is the character of a coherent
sign system. -/
theorem character_surjective (x : H.Generator) : Function.Surjective (character (H := H) x) :=
  fun ψ => ⟨ofCharacter (Classical.arbitrary _) ψ, character_ofCharacter _ ψ x⟩

/-- When every generator is joined to `x` by a domain avoiding the basepoints, the coherent sign
systems with trivial character at `x` are the gauge transformations. -/
theorem ker_character (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0) :
    (character (H := H) x).ker = (coboundary H).range := by
  ext s
  rw [MonoidHom.mem_ker, mem_range_coboundary_iff]
  refine ⟨fun h y => ?_, fun h => h x⟩
  obtain ⟨D, hD, hz⟩ := hx y
  rw [← character_eq_of_isDomainBetween s hD hz, h]

/-- **Classification of coherent sign systems.** When every generator is joined to `x` by a
domain avoiding the basepoints, the character at `x` identifies the coherent sign systems modulo
gauge transformations with the characters of the periodic domains with values in `ℤˣ`. -/
noncomputable def quotientRangeCoboundaryEquiv (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0) :
    H.CoherentSigns ⧸ (coboundary H).range ≃* AddChar H.periodicDomains ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_character x hx).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (character_surjective x))

@[simp]
theorem quotientRangeCoboundaryEquiv_mk (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0)
    (s : H.CoherentSigns) :
    quotientRangeCoboundaryEquiv x hx (QuotientGroup.mk s) = character x s := by
  rw [quotientRangeCoboundaryEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfSurjective, QuotientGroup.quotientKerEquivOfRightInverse_apply,
    QuotientGroup.kerLift_mk]

/-- The inverse of the classification sends a character `ψ` to the class of its coherent sign
system `ofCharacter r ψ`, for any reference domains `r`. -/
theorem quotientRangeCoboundaryEquiv_symm_apply (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D ∧ ∀ z, D (H.basepoint z) = 0)
    (r : H.ReferenceDomains) (ψ : AddChar H.periodicDomains ℤˣ) :
    (quotientRangeCoboundaryEquiv x hx).symm ψ = QuotientGroup.mk (ofCharacter r ψ) := by
  rw [MulEquiv.symm_apply_eq, quotientRangeCoboundaryEquiv_mk, character_ofCharacter]

end CoherentSigns

end CoherentSigns

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

section Signed

variable (H) in
/-- The **signed hat coefficient** from `x` to `y` for signs `ε(x, y, D) ∈ ℤˣ` on domains: the sum
of the signs of the domains counted by the hat differential
(`TauCeti.HeegaardRegionSystem.hatDomains`). It is `0` when infinitely many domains are counted,
matching the convention of `TauCeti.HeegaardRegionSystem.hatCoefficient`. -/
noncomputable def signedHatCoefficient (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) (x y : H.Generator) : ℤ :=
  ∑ᶠ D : H.hatDomains χ x y, (ε x y D : ℤ)

variable {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}
  {x y : H.Generator}

theorem signedHatCoefficient_def :
    H.signedHatCoefficient ε χ x y = ∑ᶠ D : H.hatDomains χ x y, (ε x y D : ℤ) :=
  (rfl)

/-- When finitely many domains are counted, the signed hat coefficient is the finite sum of their
signs. -/
theorem signedHatCoefficient_eq_sum [Fintype (H.hatDomains χ x y)] :
    H.signedHatCoefficient ε χ x y = ∑ D : H.hatDomains χ x y, (ε x y D : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- When infinitely many domains are counted, the signed hat coefficient is `0`. -/
theorem signedHatCoefficient_of_infinite (h : (H.hatDomains χ x y).Infinite) :
    H.signedHatCoefficient ε χ x y = 0 := by
  have : Infinite (H.hatDomains χ x y) := h.to_subtype
  refine finsum_of_infinite_support ?_
  simp [Function.support, Set.infinite_univ]

/-- When no domain is counted, the signed hat coefficient is `0`. -/
theorem signedHatCoefficient_eq_zero_of_hatDomains_eq_empty (h : H.hatDomains χ x y = ∅) :
    H.signedHatCoefficient ε χ x y = 0 := by
  have : IsEmpty (H.hatDomains χ x y) := by rw [h]; infer_instance
  exact finsum_of_isEmpty _

/-- In a weakly admissible diagram the signed hat differential has no diagonal terms. -/
@[simp]
theorem WeaklyAdmissible.signedHatCoefficient_self (hW : H.WeaklyAdmissible)
    (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ) (χ : Region → ℤ) (x : H.Generator) :
    H.signedHatCoefficient ε χ x x = 0 :=
  signedHatCoefficient_eq_zero_of_hatDomains_eq_empty (hW.hatDomains_self χ x)

/-- When exactly two distinct domains `D₁` and `D₂` are counted, the signed hat coefficient is the
sum of their signs. -/
theorem signedHatCoefficient_of_hatDomains_eq_pair {D₁ D₂ : Region → ℤ}
    (h : H.hatDomains χ x y = {D₁, D₂}) (hne : D₁ ≠ D₂) :
    H.signedHatCoefficient ε χ x y = ε x y D₁ + ε x y D₂ := by
  rw [signedHatCoefficient_def, finsum_set_coe_eq_finsum_mem (f := fun D => (ε x y D : ℤ)), h,
    finsum_mem_pair hne]

/-- A nonzero signed hat coefficient from `x` to `y` comes from a counted domain from `x` to `y`. -/
theorem nonempty_hatDomains_of_signedHatCoefficient_ne_zero
    (h : H.signedHatCoefficient ε χ x y ≠ 0) : (H.hatDomains χ x y).Nonempty := by
  by_contra he
  have : IsEmpty (H.hatDomains χ x y) :=
    Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp he)
  exact h (finsum_of_isEmpty _)

/-- **The signed hat coefficient modulo two** is the hat coefficient: every sign reduces to `1`. -/
@[simp]
theorem intCast_signedHatCoefficient :
    (H.signedHatCoefficient ε χ x y : ZMod 2) = H.hatCoefficient χ x y := by
  rcases (H.hatDomains χ x y).finite_or_infinite with hfin | hinf
  · have := hfin.fintype
    rw [signedHatCoefficient_eq_sum, Int.cast_sum, hatCoefficient_def, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
    simp
  · rw [signedHatCoefficient_of_infinite hinf, hatCoefficient_def, hinf.ncard, Int.cast_zero,
      Nat.cast_zero]

/-- Changing the signs by the gauge transformation of `g` multiplies the signed hat coefficient
from `x` to `y` by `g(x) g(y)`. -/
theorem signedHatCoefficient_mul_coboundary (g : H.Generator → ℤˣ) :
    H.signedHatCoefficient (ε * (coboundary H g).sign) χ x y =
      ((g x * g y : ℤˣ) : ℤ) * H.signedHatCoefficient ε χ x y := by
  rcases (H.hatDomains χ x y).finite_or_infinite with hfin | hinf
  · have := hfin.fintype
    rw [signedHatCoefficient_eq_sum, signedHatCoefficient_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hD := mem_hatDomains_iff.mp D.property
    simp [sign_coboundary_of_isDomainBetween g hD.1 hD.2.1, mul_comm]
  · rw [signedHatCoefficient_of_infinite hinf, signedHatCoefficient_of_infinite hinf, mul_zero]

variable (H) in
/-- The **signed hat differential** for signs `ε(x, y, D) ∈ ℤˣ` on domains: the `ℤ`-linear
endomorphism of the free abelian group on the generators whose coefficient from `x` to `y` is the
signed hat coefficient `TauCeti.HeegaardRegionSystem.signedHatCoefficient`. -/
noncomputable def signedHatDifferential (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ)
    (χ : Region → ℤ) : (H.Generator →₀ ℤ) →ₗ[ℤ] H.Generator →₀ ℤ :=
  Finsupp.linearCombination ℤ fun x =>
    Finsupp.equivFunOnFinite.symm (H.signedHatCoefficient ε χ x)

/-- The matrix coefficients of the signed hat differential are the signed hat coefficients. -/
@[simp]
theorem signedHatDifferential_single_apply (x y : H.Generator) (a : ℤ) :
    H.signedHatDifferential ε χ (Finsupp.single x a) y = a * H.signedHatCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the signed hat differential of a chain `c`. -/
theorem signedHatDifferential_apply (c : H.Generator →₀ ℤ) (y : H.Generator) :
    H.signedHatDifferential ε χ c y = c.sum fun x a => a * H.signedHatCoefficient ε χ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- **The signed hat differential modulo two is the hat differential.** Reducing the coefficients
of chains modulo two turns the signed hat differential into the hat differential. -/
theorem mapRange_intCast_signedHatDifferential (c : H.Generator →₀ ℤ) :
    (H.signedHatDifferential ε χ c).mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero =
      H.hatDifferential χ (c.mapRange Int.cast Int.cast_zero) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, Finsupp.mapRange_add Int.cast_add, hc, hd, Finsupp.mapRange_add Int.cast_add,
      map_add]
  | single x a =>
    ext y
    simp

/-- **Gauge invariance of the signed hat differential.** Changing the signs by the gauge
transformation of `g` conjugates the signed hat differential by the diagonal isomorphism
`x ↦ g(x) x`. -/
theorem signedHatDifferential_mul_coboundary (g : H.Generator → ℤˣ) :
    H.signedHatDifferential (ε * (coboundary H g).sign) χ =
      (Finsupp.signEquiv ℤ g).conj (H.signedHatDifferential ε χ) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  simp only [signedHatDifferential_single_apply, signedHatCoefficient_mul_coboundary,
    Units.val_mul, LinearEquiv.conj_apply_apply, Finsupp.signEquiv_symm, Finsupp.signEquiv_single,
    Int.zsmul_eq_mul, Finsupp.signEquiv_apply]
  ring

/-- The signed hat differential squares to zero after a gauge transformation of the signs exactly
when it does before. -/
theorem signedHatDifferential_mul_coboundary_comp_self_eq_zero_iff (g : H.Generator → ℤˣ) :
    H.signedHatDifferential (ε * (coboundary H g).sign) χ ∘ₗ
        H.signedHatDifferential (ε * (coboundary H g).sign) χ = 0 ↔
      H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0 := by
  rw [signedHatDifferential_mul_coboundary, ← LinearEquiv.conj_comp,
    LinearEquiv.map_eq_zero_iff]

/-- **Coherent sign systems with the same characters give conjugate signed differentials.** If the
coherent sign systems `s` and `t` have the same characters at all generators, the signed hat
differentials of `ε s` and `ε t` are conjugate by a diagonal isomorphism `x ↦ g(x) x`. -/
theorem exists_signedHatDifferential_mul_eq_conj {s t : H.CoherentSigns}
    (h : ∀ x, CoherentSigns.character x s = CoherentSigns.character x t) :
    ∃ g, H.signedHatDifferential (ε * t.sign) χ =
      (Finsupp.signEquiv ℤ g).conj (H.signedHatDifferential (ε * s.sign) χ) := by
  obtain ⟨g, rfl⟩ := CoherentSigns.exists_eq_mul_coboundary h
  exact ⟨g, by rw [CoherentSigns.sign_mul, ← mul_assoc, signedHatDifferential_mul_coboundary]⟩

end Signed

end HeegaardRegionSystem

end TauCeti
