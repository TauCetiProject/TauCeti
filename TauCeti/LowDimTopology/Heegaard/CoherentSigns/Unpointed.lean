/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CoherentSigns
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Coherent sign systems through the basepoints

Ozsváth and Szabó orient the moduli spaces of all Whitney disks, not only of those avoiding the
basepoints: the minus, infinity and plus flavors of Heegaard Floer homology count disks through
the basepoint with powers of `U`, so their integral differentials need orientations of these disks
too. Two orientation systems differ by a sign on every disk, multiplicative under juxtaposition.
For the abstract region incidence data `TauCeti.HeegaardRegionSystem`, with domains in place of
Whitney disks, these changes are the coherent sign systems of the diagram with its basepoints
forgotten, `H.unpointed.CoherentSigns`: a sign `s(x, y, D) ∈ ℤˣ` on every domain `D` from `x` to
`y`, through the basepoints or not. The general theory of
`TauCeti.LowDimTopology.Heegaard.CoherentSigns` applies to them as it stands: they form a group,
the gauge transformations are `coboundary H.unpointed`, and their characters are defined on all
the domains from a generator to itself (`mem_periodicDomains_unpointed_iff`). This file relates
them to the coherent sign systems `H.CoherentSigns` on the domains avoiding the basepoints.

* **Restriction.** Restricting to the domains avoiding the basepoints gives a coherent sign system
  of `H` (`CoherentSigns.restrict`), and the restriction of a gauge transformation is the gauge
  transformation of the same signs on the generators (`CoherentSigns.restrict_coboundary`).
* **The sign of the surface.** The whole surface `Σ = 1` is a domain from every generator to
  itself through every basepoint. Its sign `s(x, x, Σ)` (`CoherentSigns.surfaceSign`) is the same at
  two generators joined by a domain, and a gauge transformation gives it the sign `1`.

**A single basepoint.** In a diagram with a single basepoint `z`, a domain `D` from `x` to `y` is
the domain `D - n_z(D) Σ` from `x` to `y` avoiding `z`, followed by `n_z(D)` copies of `Σ` at `y`.
So a coherent sign system through the basepoint is determined by its restriction and the sign of
the surface:

`s(x, y, D) = s(x, y, D - n_z(D) Σ) s(y, y, Σ)^{n_z(D)}`

(`CoherentSigns.sign_eq_sign_restrict_mul_zpow`,
`CoherentSigns.eq_of_restrict_eq_of_surfaceSign_eq`). Conversely the right-hand side, for a
coherent sign system `s₀` on the domains avoiding `z` and a sign `ε` in place of `s(y, y, Σ)`,
is a coherent sign system through the basepoint (`CoherentSigns.extend`), restricting to `s₀` and
giving the surface the sign `ε`. Hence:

* every coherent sign system on the domains avoiding the basepoint extends through it
  (`CoherentSigns.restrict_surjective`), uniquely if the whole surface is to have the sign `1`:
  restriction identifies the systems giving the surface the sign `1` with the coherent sign systems
  on the domains avoiding the basepoint (`CoherentSigns.kerSurfaceSignEquiv`);
* a coherent sign system through the basepoint is a gauge transformation exactly when the
  characters of its restriction are trivial and it gives the surface the sign `1`
  (`CoherentSigns.mem_range_coboundary_unpointed_iff`);
* when every generator is joined to `x` by a domain, the coherent sign systems through the
  basepoint modulo gauge transformations are the pairs of a character of the periodic domains with
  values in `ℤˣ` and a sign (`CoherentSigns.quotientRangeCoboundaryUnpointedEquiv`). The domains
  from `x` to itself are the sums of a periodic domain and a multiple of `Σ`
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains`), so
  these pairs are the characters of the domains from `x` to itself, which the classification
  `CoherentSigns.quotientRangeCoboundaryEquiv` of the diagram with its basepoints forgotten gives.
  On a geometric diagram of `Y` this is the splitting `π₂(x, x) ≅ ℤ ⊕ H¹(Y; ℤ)` of Ozsváth and
  Szabó, whose identification with the domains is geometric and is not formalized here.

The hat differential counts only domains avoiding the basepoints, so a coherent sign system
through the basepoints changes the signed hat coefficients as its restriction does
(`TauCeti.HeegaardRegionSystem.signedHatCoefficient_mul_sign_restrict`). Diagrams with several
basepoints, where the whole surface is replaced by the components of `Σ - α`, are not treated
here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.CoherentSigns.restrict`: restriction of a coherent sign system
  through the basepoints to the domains avoiding them.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.surfaceSign`: the sign of the whole surface at each
  generator.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.extend`: the extension through a single basepoint of
  a coherent sign system on the domains avoiding it, with a prescribed sign of the surface.

## Main results

* `TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_zpow`: with a single
  basepoint, the sign of a domain from the restriction and the sign of the surface.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.restrict_surjective`: every coherent sign system on
  the domains avoiding the basepoint extends through it.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.kerSurfaceSignEquiv`: the systems giving the
  surface the sign `1` are the coherent sign systems on the domains avoiding the basepoint.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_unpointed_iff`: the gauge
  transformations are the systems with trivial characters giving the surface the sign `1`.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryUnpointedEquiv`: the
  coherent sign systems through the basepoint modulo gauge transformations are the pairs of a
  character of the periodic domains and a sign.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the splitting
  `π₂(x, x) ≅ ℤ ⊕ H¹(Y; ℤ)`, the factor `ℤ` generated by the class of the sphere, whose domain is
  the whole surface) and §3 (coherent orientation systems on all Whitney disks and their
  classification).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

namespace CoherentSigns

variable (s : H.unpointed.CoherentSigns) {x y : H.Generator} {D : Region → ℤ}

open Classical in
/-- The **restriction** of a coherent sign system through the basepoints, a coherent sign system of
the diagram with its basepoints forgotten, to the domains avoiding the basepoints. -/
noncomputable def restrict : H.unpointed.CoherentSigns →* H.CoherentSigns where
  toFun s :=
    { sign x y D := if ∀ z, D (H.basepoint z) = 0 then s.sign x y D else 1
      sign_add {x y w D E} hD hz hE hz' := by
        rw [ite_eq_left fun z => by simp [hz z, hz' z], ite_eq_left hz, ite_eq_left hz',
          s.sign_add (H.isDomainBetween_unpointed.mpr hD) isEmptyElim
            (H.isDomainBetween_unpointed.mpr hE) isEmptyElim]
      sign_eq_one {x y D} h := by
        split_ifs with hz
        · exact s.sign_eq_one fun hD => h ⟨H.isDomainBetween_unpointed.mp hD.1, hz⟩
        · rfl }
  map_one' := ext_of_forall fun x y D _ hz => by simp [hz]
  map_mul' s t := ext_of_forall fun x y D _ hz => by simp [hz]

open Classical in
/-- The sign of a domain in the restriction: that of the system on the domains avoiding the
basepoints, and `1` otherwise. -/
theorem sign_restrict (x y : H.Generator) (D : Region → ℤ) :
    (restrict s).sign x y D = if ∀ z, D (H.basepoint z) = 0 then s.sign x y D else 1 :=
  (rfl)

/-- On a domain avoiding the basepoints, the restriction has the sign of the system. -/
theorem sign_restrict_of_forall_apply_basepoint_eq_zero
    (hz : ∀ z, D (H.basepoint z) = 0) : (restrict s).sign x y D = s.sign x y D := by
  rw [sign_restrict, ite_eq_left hz]

/-- The restriction of the gauge transformation of `g` through the basepoints is the gauge
transformation of `g` on the domains avoiding the basepoints. -/
@[simp]
theorem restrict_coboundary (g : H.Generator → ℤˣ) :
    restrict (coboundary H.unpointed g) = coboundary H g :=
  ext_of_forall fun x y D hD hz => by
    rw [sign_restrict_of_forall_apply_basepoint_eq_zero _ hz,
      sign_coboundary_of_isDomainBetween (H := H.unpointed) g
        (H.isDomainBetween_unpointed.mpr hD) isEmptyElim,
      sign_coboundary_of_isDomainBetween g hD hz]

/-- The **sign of the whole surface** at each generator, `x ↦ s(x, x, Σ)` for a coherent sign
system through the basepoints, where the whole surface `Σ = 1` is a domain from every generator to
itself (`isDomainBetween_one`) through every basepoint. -/
def surfaceSign : H.unpointed.CoherentSigns →* (H.Generator → ℤˣ) where
  toFun s x := s.sign x x 1
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem surfaceSign_apply (x : H.Generator) : surfaceSign s x = s.sign x x 1 :=
  (rfl)

/-- The sign of the whole surface is its value under the character. -/
theorem surfaceSign_eq_character (x : H.Generator) :
    surfaceSign s x =
      character (H := H.unpointed) x s ⟨1, H.one_mem_periodicDomains_unpointed⟩ := by
  rw [character_apply, surfaceSign_apply]

/-- The signs of the whole surface at two generators joined by a domain agree. -/
theorem surfaceSign_eq_of_isDomainBetween (hD : H.IsDomainBetween x y D) :
    surfaceSign s x = surfaceSign s y := by
  rw [surfaceSign_eq_character, surfaceSign_eq_character,
    character_eq_of_isDomainBetween s (H.isDomainBetween_unpointed.mpr hD) isEmptyElim]

/-- A gauge transformation gives the whole surface the sign `g(x) g(x) = 1`. -/
@[simp]
theorem surfaceSign_coboundary (g : H.Generator → ℤˣ) :
    surfaceSign (coboundary H.unpointed g) = 1 :=
  funext fun x => by rw [surfaceSign_apply, sign_coboundary_self, Pi.one_apply]

section SingleBasepoint

variable [Subsingleton Basepoint]

/-- In a diagram with a single basepoint `z`, removing `n_z(D)` copies of the whole surface from a
domain `D` leaves a domain with multiplicity zero at the basepoint. -/
private theorem sub_smul_one_apply_basepoint_eq_zero (z z' : Basepoint) (D : Region → ℤ) :
    (D - D (H.basepoint z) • 1) (H.basepoint z') = 0 := by
  simp [Subsingleton.elim z' z]

variable (z : Basepoint)

/-- **Signs through the basepoint.** In a diagram with a single basepoint `z`, the sign of a
domain `D` from `x` to `y` is that of the domain `D - n_z(D) Σ` avoiding `z` in the restriction,
times the sign of the whole surface at `y` to the power `n_z(D)`. -/
theorem sign_eq_sign_restrict_mul_zpow (hD : H.IsDomainBetween x y D) :
    s.sign x y D = (restrict s).sign x y (D - D (H.basepoint z) • 1) *
      surfaceSign s y ^ D (H.basepoint z) := by
  -- `m ↦ s(y, y, m Σ)` is the character at `y` on the multiples of `Σ`.
  have hS : s.sign y y (D (H.basepoint z) • 1) = surfaceSign s y ^ D (H.basepoint z) := by
    simpa using
      (character (H := H.unpointed) y s).map_zsmul_eq_zpow (D (H.basepoint z))
        ⟨1, H.one_mem_periodicDomains_unpointed⟩
  rw [sign_restrict_of_forall_apply_basepoint_eq_zero _
      (sub_smul_one_apply_basepoint_eq_zero z · D), ← hS,
    ← s.sign_add (H.isDomainBetween_unpointed.mpr (hD.sub_smul_one _)) isEmptyElim
      (isDomainBetween_of_mem_periodicDomains
        (zsmul_mem H.one_mem_periodicDomains_unpointed _) y) isEmptyElim, sub_add_cancel]

/-- In a diagram with at most one basepoint, a coherent sign system through the basepoint is
determined by its restriction to the domains avoiding the basepoint and the signs of the whole
surface. -/
theorem eq_of_restrict_eq_of_surfaceSign_eq {s t : H.unpointed.CoherentSigns}
    (h : restrict s = restrict t) (h' : surfaceSign s = surfaceSign t) : s = t := by
  refine ext_of_forall fun x y D hD _ => ?_
  replace hD := H.isDomainBetween_unpointed.mp hD
  rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z⟩⟩
  · rw [← sign_restrict_of_forall_apply_basepoint_eq_zero s isEmptyElim, h,
      sign_restrict_of_forall_apply_basepoint_eq_zero t isEmptyElim]
  · rw [sign_eq_sign_restrict_mul_zpow s z hD, sign_eq_sign_restrict_mul_zpow t z hD, h, h']

open Classical in
/-- The **extension through the basepoint** `z` of a coherent sign system `s₀` on the domains
avoiding `z`, with the sign `ε` for the whole surface: the coherent sign system through the
basepoint with `s(x, y, D) = s₀(x, y, D - n_z(D) Σ) ε^{n_z(D)}`. It restricts to `s₀`
(`CoherentSigns.restrict_extend`) and gives the surface the sign `ε`
(`CoherentSigns.surfaceSign_extend`). -/
noncomputable def extend : H.CoherentSigns × ℤˣ →* H.unpointed.CoherentSigns where
  toFun p :=
    { sign x y D := if H.IsDomainBetween x y D then
        p.1.sign x y (D - D (H.basepoint z) • 1) * p.2 ^ D (H.basepoint z) else 1
      sign_add {x y w D E} hD _ hE _ := by
        replace hD := H.isDomainBetween_unpointed.mp hD
        replace hE := H.isDomainBetween_unpointed.mp hE
        have h : D + E - (D + E) (H.basepoint z) • 1 =
            D - D (H.basepoint z) • 1 + (E - E (H.basepoint z) • 1) := by
          rw [Pi.add_apply, add_smul]
          abel
        rw [ite_eq_left (hD.add hE), ite_eq_left hD, ite_eq_left hE, h,
          p.1.sign_add (hD.sub_smul_one _) (sub_smul_one_apply_basepoint_eq_zero z · D)
            (hE.sub_smul_one _) (sub_smul_one_apply_basepoint_eq_zero z · E), Pi.add_apply,
          zpow_add]
        exact mul_mul_mul_comm _ _ _ _
      sign_eq_one h := ite_eq_right fun hD => h ⟨H.isDomainBetween_unpointed.mpr hD, isEmptyElim⟩ }
  map_one' := ext_of_forall fun x y D _ _ => by simp
  map_mul' p q := ext_of_forall fun x y D hD _ => by
    simp only [sign_mul, Pi.mul_apply, ite_eq_left (H.isDomainBetween_unpointed.mp hD),
      Prod.fst_mul, Prod.snd_mul, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

/-- The sign of a domain in the extension through the basepoint `z` of a coherent sign system `s₀`
with the sign `ε` for the surface. -/
theorem sign_extend_of_isDomainBetween (p : H.CoherentSigns × ℤˣ) (hD : H.IsDomainBetween x y D) :
    (extend z p).sign x y D =
      p.1.sign x y (D - D (H.basepoint z) • 1) * p.2 ^ D (H.basepoint z) :=
  ite_eq_left hD

/-- The extension through the basepoint `z` with the sign `ε` for the surface gives the whole
surface the sign `ε` at every generator. -/
@[simp]
theorem sign_extend_self_one (p : H.CoherentSigns × ℤˣ) (x : H.Generator) :
    (extend z p).sign x x 1 = p.2 := by
  rw [sign_extend_of_isDomainBetween z p (isDomainBetween_one x)]
  simp

/-- The extension through the basepoint of a coherent sign system restricts to it. -/
@[simp]
theorem restrict_extend (p : H.CoherentSigns × ℤˣ) : restrict (extend z p) = p.1 :=
  ext_of_forall fun x y D hD hz => by
    rw [sign_restrict_of_forall_apply_basepoint_eq_zero _ hz,
      sign_extend_of_isDomainBetween z p hD]
    simp [hz z]

/-- The extension through the basepoint with the sign `ε` for the surface gives the surface the
sign `ε` at every generator. -/
@[simp]
theorem surfaceSign_extend (p : H.CoherentSigns × ℤˣ) :
    surfaceSign (extend z p) = fun _ => p.2 :=
  funext fun x => by rw [surfaceSign_apply, sign_extend_self_one]

/-- In a diagram with at most one basepoint, every coherent sign system on the domains avoiding the
basepoint is the restriction of a coherent sign system through the basepoint. -/
theorem restrict_surjective : Function.Surjective (restrict (H := H)) := by
  rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z⟩⟩
  · -- Without a basepoint every domain avoids the basepoints.
    refine fun s₀ => ⟨⟨s₀.sign, fun hD _ hE _ =>
      s₀.sign_add (H.isDomainBetween_unpointed.mp hD) isEmptyElim
        (H.isDomainBetween_unpointed.mp hE) isEmptyElim,
      fun h => s₀.sign_eq_one fun h' => h ⟨H.isDomainBetween_unpointed.mpr h'.1, isEmptyElim⟩⟩, ?_⟩
    exact ext_of_forall fun x y D _ hz => sign_restrict_of_forall_apply_basepoint_eq_zero _ hz
  · exact fun s₀ => ⟨extend z (s₀, 1), restrict_extend z _⟩

/-- **Normalized coherent sign systems.** In a diagram with a single basepoint `z`, restriction
identifies the coherent sign systems through the basepoint giving the whole surface the sign `1`
at every generator with the coherent sign systems on the domains avoiding the basepoint. The
inverse is the extension through `z` with the sign `1` for the surface. -/
noncomputable def kerSurfaceSignEquiv : (surfaceSign (H := H)).ker ≃* H.CoherentSigns where
  toFun s := restrict s.val
  invFun s₀ := ⟨extend z (s₀, 1), by simp [MonoidHom.mem_ker, Pi.one_def]⟩
  left_inv s := Subtype.ext (eq_of_restrict_eq_of_surfaceSign_eq (restrict_extend z _)
    (by rw [surfaceSign_extend, MonoidHom.mem_ker.mp s.property, Pi.one_def]))
  right_inv s₀ := restrict_extend z _
  map_mul' s t := map_mul restrict s.val t.val

@[simp]
theorem kerSurfaceSignEquiv_apply (s : (surfaceSign (H := H)).ker) :
    kerSurfaceSignEquiv z s = restrict s.val :=
  (rfl)

@[simp]
theorem coe_kerSurfaceSignEquiv_symm_apply (s₀ : H.CoherentSigns) :
    ((kerSurfaceSignEquiv z).symm s₀ : H.unpointed.CoherentSigns) = extend z (s₀, 1) :=
  (rfl)

/-- **Coherent sign systems through the basepoint up to gauge.** In a diagram with at most one
basepoint, a coherent sign system through the basepoint is a gauge transformation exactly when the
characters of its restriction are trivial and it gives the whole surface the sign `1` at every
generator. -/
theorem mem_range_coboundary_unpointed_iff {s : H.unpointed.CoherentSigns} :
    s ∈ (coboundary H.unpointed).range ↔
      (∀ x, character x (restrict s) = 1) ∧ surfaceSign s = 1 := by
  rw [← mem_range_coboundary_iff]
  refine ⟨?_, fun ⟨⟨g, hg⟩, h⟩ => ⟨g, eq_of_restrict_eq_of_surfaceSign_eq ?_ ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, (restrict_coboundary (H := H) g).symm⟩, surfaceSign_coboundary g⟩
  · rw [restrict_coboundary, hg]
  · rw [surfaceSign_coboundary, h]

/-- When every generator is joined to `x` by a domain, the coherent sign systems through the
basepoint whose restriction has trivial character at `x` and which give the whole surface the
sign `1` at `x` are the gauge transformations. -/
private theorem ker_prod_eq_range_coboundary_unpointed (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    (((character x).comp restrict).prod ((Pi.evalMonoidHom _ x).comp surfaceSign)).ker =
      (coboundary H.unpointed).range := by
  ext s
  simp only [MonoidHom.mem_ker, mem_range_coboundary_unpointed_iff, MonoidHom.prod_apply,
    Prod.mk_eq_one, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun y => ?_, funext fun y => ?_⟩, fun ⟨h₁, h₂⟩ =>
    ⟨h₁ x, congr_fun h₂ x⟩⟩
  · obtain ⟨D, hD⟩ := hx y
    -- Remove the copies of the whole surface through the basepoint, if there is one.
    rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z⟩⟩
    · rw [← character_eq_of_isDomainBetween _ hD isEmptyElim, h₁]
    · rw [← character_eq_of_isDomainBetween _ (hD.sub_smul_one (D (H.basepoint z)))
        (sub_smul_one_apply_basepoint_eq_zero z · D), h₁]
  · obtain ⟨D, hD⟩ := hx y
    rw [← surfaceSign_eq_of_isDomainBetween s hD, h₂, Pi.one_apply]

/-- **Classification of coherent sign systems through the basepoint.** In a diagram with a single
basepoint `z` in which every generator is joined to `x` by a domain, the character at `x` of the
restriction and the sign of the whole surface identify the coherent sign systems through the
basepoint modulo gauge transformations with the pairs of a character of the periodic domains with
values in `ℤˣ` and a sign. -/
noncomputable def quotientRangeCoboundaryUnpointedEquiv (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    H.unpointed.CoherentSigns ⧸ (coboundary H.unpointed).range ≃*
      AddChar H.periodicDomains ℤˣ × ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_prod_eq_range_coboundary_unpointed x hx).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun p =>
      ⟨extend z (ofCharacter (Classical.arbitrary _) p.1, p.2), by simp⟩)

@[simp]
theorem quotientRangeCoboundaryUnpointedEquiv_mk (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (s : H.unpointed.CoherentSigns) :
    quotientRangeCoboundaryUnpointedEquiv z x hx (QuotientGroup.mk s) =
      (character x (restrict s), surfaceSign s x) := by
  rw [quotientRangeCoboundaryUnpointedEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact (TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ s).trans (by simp)

/-- The inverse of the classification sends a character `ψ` and a sign `ε` to the class of the
extension through the basepoint of the coherent sign system `ofCharacter r ψ`, for any reference
domains `r`, with the sign `ε` for the surface. -/
theorem quotientRangeCoboundaryUnpointedEquiv_symm_apply (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (r : H.ReferenceDomains)
    (p : AddChar H.periodicDomains ℤˣ × ℤˣ) :
    (quotientRangeCoboundaryUnpointedEquiv z x hx).symm p =
      QuotientGroup.mk (extend z (ofCharacter r p.1, p.2)) := by
  rw [MulEquiv.symm_apply_eq, quotientRangeCoboundaryUnpointedEquiv_mk]
  simp

end SingleBasepoint

end CoherentSigns

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The hat differential counts only domains avoiding the basepoints, so changing the signs `ε` of
the counted domains by a coherent sign system through the basepoints changes the signed hat
coefficients as its restriction does. -/
theorem signedHatCoefficient_mul_sign_restrict
    (ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ) (χ : Region → ℤ)
    (s : H.unpointed.CoherentSigns) (x y : H.Generator) :
    H.signedHatCoefficient (ε * (CoherentSigns.restrict s).sign) χ x y =
      H.signedHatCoefficient (ε * s.sign) χ x y := by
  simp only [signedHatCoefficient_def]
  exact finsum_congr fun D => by
    simp only [Pi.mul_apply,
      CoherentSigns.sign_restrict_of_forall_apply_basepoint_eq_zero s
        (mem_hatDomains_iff.mp D.property).2.1]

end HeegaardRegionSystem

end TauCeti
