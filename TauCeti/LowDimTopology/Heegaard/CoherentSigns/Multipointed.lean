/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Coherent sign systems through several basepoints

In a multipointed Heegaard diagram `(Σ, α, β, z₁, …, z_b)`, the minus flavor of Heegaard Floer
homology counts holomorphic disks through every basepoint, recording the multiplicity `n_{zᵢ}` at
`zᵢ` as a power of a variable `Uᵢ`. Over the integers these counts need orientations of the disks
through the basepoints, and two orientation systems differ by a coherent sign system of the diagram
with its basepoints forgotten, `H.unpointed.CoherentSigns`
(`TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed`). With a single basepoint such a system
is determined by its restriction to the domains avoiding the basepoint and by the sign of the whole
surface. This file treats several basepoints, where the whole surface is replaced by the domains of
the components of `Σ - α`.

Suppose that distinct basepoints lie in distinct components of `Σ - α`, as they do in a balanced
diagram (`TauCeti.HeegaardRegionSystem.IsBalanced`), and write `A(z)` for the domain of the
component of `Σ - α` containing `z` (`TauCeti.HeegaardRegionSystem.alphaComponentDomain`). Each
`A(z)` is a domain from every generator to itself, with multiplicity one at `z` and zero at the
other basepoints. So a domain `D` from `x` to `y` is the domain `D - ∑_z n_z(D) A(z)` from `x` to
`y` avoiding the basepoints, followed by `n_z(D)` copies of each `A(z)` at `y`.

* **The signs of the components.** For a coherent sign system `s` through the basepoints, the sign
  `s(x, x, A(z))` of the component of each basepoint (`CoherentSigns.componentSign`) is the same at
  two generators joined by a domain, and a gauge transformation gives it the sign `1`. When every
  region lies in the component of a basepoint, the whole surface is `∑_z A(z)` and its sign is the
  product of the signs of the components (`CoherentSigns.surfaceSign_eq_prod_componentSign`).
* **Signs through the basepoints.** The sign of a domain `D` from `x` to `y` is

  `s(x, y, D) = s(x, y, D - ∑_z n_z(D) A(z)) ∏_z s(y, y, A(z))^{n_z(D)}`

  (`CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow`), so a coherent sign system through the
  basepoints is determined by its restriction and the signs of the components
  (`CoherentSigns.eq_of_restrict_eq_of_componentSign_eq`). Conversely the right-hand side, for a
  coherent sign system `s₀` on the domains avoiding the basepoints and signs `ε_z` in place of
  `s(y, y, A(z))`, is a coherent sign system through the basepoints
  (`CoherentSigns.extendComponents`), restricting to `s₀` and giving each `A(z)` the sign `ε_z`.

Hence:

* every coherent sign system on the domains avoiding the basepoints extends through them
  (`CoherentSigns.restrict_surjective`), uniquely if every component of a basepoint is to have the
  sign `1` (`CoherentSigns.kerComponentSignEquiv`);
* a coherent sign system through the basepoints is a gauge transformation exactly when the
  characters of its restriction are trivial and every component of a basepoint has the sign `1`
  (`CoherentSigns.mem_range_coboundary_unpointed_iff_componentSign`);
* when every generator is joined to `x` by a domain, the coherent sign systems through the
  basepoints modulo gauge transformations are the pairs of a character of the periodic domains with
  values in `ℤˣ` and a sign for each basepoint
  (`CoherentSigns.quotientRangeCoboundaryComponentSignEquiv`). The domains from `x` to itself are
  the sums of a periodic domain and a combination of the `A(z)`
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_self_iff_sub_sum_smul_mem_periodicDomains`), so
  these pairs are the characters of the domains from `x` to itself, which the classification
  `CoherentSigns.quotientRangeCoboundaryEquiv` of the diagram with its basepoints forgotten gives.
  On a geometric diagram the periodic domains stand for `H₂(Y; ℤ)`, an identification which is
  geometric and is not formalized here.

With a single basepoint the hypothesis on the components always holds, and these statements are
the counterparts, with the component `A(z)` of the basepoint in place of the whole surface, of the
results of `TauCeti.LowDimTopology.Heegaard.CoherentSigns.Unpointed`; the two agree when the
component of the basepoint is the whole surface.

## Main definitions

* `TauCeti.HeegaardRegionSystem.CoherentSigns.componentSign`: the signs of the components of
  `Σ - α` containing the basepoints, at each generator.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.extendComponents`: the extension through the
  basepoints of a coherent sign system on the domains avoiding them, with prescribed signs of the
  components.

## Main results

* `TauCeti.HeegaardRegionSystem.CoherentSigns.sign_eq_sign_restrict_mul_prod_zpow`: the sign of a
  domain from the restriction and the signs of the components.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.restrict_surjective`: every coherent sign system on
  the domains avoiding the basepoints extends through them.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.kerComponentSignEquiv`: the systems giving every
  component the sign `1` are the coherent sign systems on the domains avoiding the basepoints.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.mem_range_coboundary_unpointed_iff_componentSign`:
  the gauge transformations are the systems with trivial characters giving every component the
  sign `1`.
* `TauCeti.HeegaardRegionSystem.CoherentSigns.quotientRangeCoboundaryComponentSignEquiv`: the
  coherent sign systems through the basepoints modulo gauge transformations are the pairs of a
  character of the periodic domains and a sign for each basepoint.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems on
  all Whitney disks and their classification).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multipointed Heegaard diagrams,
  their classes `π₂(x, x)` and the components of `Σ - α`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

open Finset

namespace CoherentSigns

variable (s : H.unpointed.CoherentSigns) {x y : H.Generator} {D : Region → ℤ}

/-- The **signs of the components** of `Σ - α` containing the basepoints, at each generator:
`(x, z) ↦ s(x, x, A(z))` for a coherent sign system through the basepoints, where the domain
`A(z)` of the component of `z` is a domain from every generator to itself
(`isDomainBetween_alphaComponentDomain`). -/
noncomputable def componentSign : H.unpointed.CoherentSigns →* (H.Generator → Basepoint → ℤˣ) where
  toFun s x z := s.sign x x (H.alphaComponentDomain (H.basepoint z))
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem componentSign_apply (x : H.Generator) (z : Basepoint) :
    componentSign s x z = s.sign x x (H.alphaComponentDomain (H.basepoint z)) :=
  (rfl)

/-- The sign of the component of a basepoint is the value of the character on its domain. -/
theorem componentSign_eq_character (x : H.Generator) (z : Basepoint) :
    componentSign s x z = character (H := H.unpointed) x s
      ⟨_, (H.mem_periodicDomains_unpointed_iff x).mpr
        (H.isDomainBetween_alphaComponentDomain x (H.basepoint z))⟩ := by
  rw [character_apply, componentSign_apply]

/-- The signs of the components at two generators joined by a domain agree. -/
theorem componentSign_eq_of_isDomainBetween (hD : H.IsDomainBetween x y D) :
    componentSign s x = componentSign s y :=
  funext fun z => by
    rw [componentSign_eq_character, componentSign_eq_character,
      character_eq_of_isDomainBetween s (H.isDomainBetween_unpointed.mpr hD) isEmptyElim]

/-- A gauge transformation gives the component of every basepoint the sign `g(x) g(x) = 1`. -/
@[simp]
theorem componentSign_coboundary (g : H.Generator → ℤˣ) :
    componentSign (coboundary H.unpointed g) = 1 :=
  funext fun x => funext fun _ => by
    rw [componentSign_apply, sign_coboundary_self, Pi.one_apply, Pi.one_apply]

section Components

variable (hz : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')

include hz

variable [Fintype Basepoint]

/-- **Signs through the basepoints.** When distinct basepoints lie in distinct components of
`Σ - α`, the sign of a domain `D` from `x` to `y` is that of the domain `D - ∑_z n_z(D) A(z)`
avoiding the basepoints in the restriction, times the product of the signs of the components at
`y` to the powers `n_z(D)`. -/
theorem sign_eq_sign_restrict_mul_prod_zpow (hD : H.IsDomainBetween x y D) :
    s.sign x y D =
      (restrict s).sign x y
          (D - ∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z)) *
        ∏ z, componentSign s y z ^ D (H.basepoint z) := by
  simp only [componentSign_apply]
  conv_lhs =>
    rw [← sub_add_cancel D (∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z))]
  rw [s.sign_add (H.isDomainBetween_unpointed.mpr (hD.sub_sum_smul_alphaComponentDomain _))
      isEmptyElim
      (H.isDomainBetween_unpointed.mpr (H.isDomainBetween_sum_smul_alphaComponentDomain y _))
      isEmptyElim,
    sign_sum_zsmul s y _ _ fun z => (H.mem_periodicDomains_unpointed_iff y).mpr
      (H.isDomainBetween_alphaComponentDomain y _),
    sign_restrict_of_forall_apply_basepoint_eq_zero _
      (sub_sum_smul_alphaComponentDomain_apply_basepoint hz D)]

omit [Fintype Basepoint] in
/-- When distinct basepoints lie in distinct components of `Σ - α`, a coherent sign system through
the basepoints is determined by its restriction to the domains avoiding the basepoints and the
signs of the components of the basepoints. -/
theorem eq_of_restrict_eq_of_componentSign_eq [Finite Basepoint] {s t : H.unpointed.CoherentSigns}
    (h : restrict s = restrict t) (h' : componentSign s = componentSign t) : s = t :=
  have := Fintype.ofFinite Basepoint
  ext_of_forall fun x y D hD _ => by
    replace hD := H.isDomainBetween_unpointed.mp hD
    rw [sign_eq_sign_restrict_mul_prod_zpow s hz hD, sign_eq_sign_restrict_mul_prod_zpow t hz hD,
      h, h']

open Classical in
/-- The **extension through the basepoints** of a coherent sign system `s₀` on the domains
avoiding them, with the sign `ε_z` for the component of each basepoint `z`, when distinct
basepoints lie in distinct components of `Σ - α`: the coherent sign system through the basepoints
with `s(x, y, D) = s₀(x, y, D - ∑_z n_z(D) A(z)) ∏_z ε_z^{n_z(D)}`. It restricts to `s₀`
(`CoherentSigns.restrict_extendComponents`) and gives the component of each basepoint `z` the sign
`ε_z` (`CoherentSigns.componentSign_extendComponents`). -/
noncomputable def extendComponents :
    H.CoherentSigns × (Basepoint → ℤˣ) →* H.unpointed.CoherentSigns where
  toFun p :=
    { sign x y D := if H.IsDomainBetween x y D then
        p.1.sign x y (D - ∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z)) *
          ∏ z, p.2 z ^ D (H.basepoint z) else 1
      sign_add {x y w D E} hD _ hE _ := by
        replace hD := H.isDomainBetween_unpointed.mp hD
        replace hE := H.isDomainBetween_unpointed.mp hE
        have h : D + E - ∑ z, (D + E) (H.basepoint z) • H.alphaComponentDomain (H.basepoint z) =
            D - ∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z) +
              (E - ∑ z, E (H.basepoint z) • H.alphaComponentDomain (H.basepoint z)) := by
          simp only [Pi.add_apply, add_smul, sum_add_distrib]
          abel
        rw [ite_eq_left (hD.add hE), ite_eq_left hD, ite_eq_left hE, h,
          p.1.sign_add (hD.sub_sum_smul_alphaComponentDomain _)
            (sub_sum_smul_alphaComponentDomain_apply_basepoint hz D)
            (hE.sub_sum_smul_alphaComponentDomain _)
            (sub_sum_smul_alphaComponentDomain_apply_basepoint hz E)]
        simp only [Pi.add_apply, zpow_add, prod_mul_distrib]
        exact mul_mul_mul_comm _ _ _ _
      sign_eq_one h := ite_eq_right fun hD => h ⟨H.isDomainBetween_unpointed.mpr hD, isEmptyElim⟩ }
  map_one' := ext_of_forall fun x y D _ _ => by simp
  map_mul' p q := ext_of_forall fun x y D hD _ => by
    simp only [sign_mul, Pi.mul_apply, ite_eq_left (H.isDomainBetween_unpointed.mp hD),
      Prod.fst_mul, Prod.snd_mul, mul_zpow, prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

/-- The sign of a domain in the extension through the basepoints of a coherent sign system `s₀`
with the signs `ε` for the components. -/
theorem sign_extendComponents_of_isDomainBetween (p : H.CoherentSigns × (Basepoint → ℤˣ))
    (hD : H.IsDomainBetween x y D) :
    (extendComponents hz p).sign x y D =
      p.1.sign x y (D - ∑ z, D (H.basepoint z) • H.alphaComponentDomain (H.basepoint z)) *
        ∏ z, p.2 z ^ D (H.basepoint z) :=
  ite_eq_left hD

/-- The extension through the basepoints with the signs `ε` for the components gives the
component of each basepoint `z` the sign `ε_z` at every generator. -/
@[simp]
theorem componentSign_extendComponents (p : H.CoherentSigns × (Basepoint → ℤˣ)) :
    componentSign (extendComponents hz p) = fun _ => p.2 := by
  classical
  refine funext fun x => funext fun z => ?_
  rw [componentSign_apply, sign_extendComponents_of_isDomainBetween hz p
      (H.isDomainBetween_alphaComponentDomain x _)]
  simp only [H.alphaComponentDomain_basepoint_apply_basepoint hz, ite_smul, one_smul, zero_smul,
    sum_ite_eq', mem_univ, ite_true, sub_self, sign_zero, one_mul]
  rw [prod_eq_single z (fun _ _ h => by rw [ite_eq_right h, zpow_zero]) (by simp),
    ite_eq_left rfl, zpow_one]

/-- The extension through the basepoints of a coherent sign system restricts to it. -/
@[simp]
theorem restrict_extendComponents (p : H.CoherentSigns × (Basepoint → ℤˣ)) :
    restrict (extendComponents hz p) = p.1 :=
  ext_of_forall fun x y D hD hD₀ => by
    rw [sign_restrict_of_forall_apply_basepoint_eq_zero _ hD₀,
      sign_extendComponents_of_isDomainBetween hz p hD]
    simp [hD₀]

omit [Fintype Basepoint] in
/-- When distinct basepoints lie in distinct components of `Σ - α`, every coherent sign system on
the domains avoiding the basepoints is the restriction of a coherent sign system through the
basepoints. -/
theorem restrict_surjective [Finite Basepoint] : Function.Surjective (restrict (H := H)) :=
  have := Fintype.ofFinite Basepoint
  fun s₀ => ⟨extendComponents hz (s₀, 1), restrict_extendComponents hz _⟩

/-- **Normalized coherent sign systems.** When distinct basepoints lie in distinct components of
`Σ - α`, restriction identifies the coherent sign systems through the basepoints giving the
component of every basepoint the sign `1` at every generator with the coherent sign systems on the
domains avoiding the basepoints. The inverse is the extension through the basepoints with the
sign `1` for every component. -/
noncomputable def kerComponentSignEquiv : (componentSign (H := H)).ker ≃* H.CoherentSigns where
  toFun s := restrict s.val
  invFun s₀ := ⟨extendComponents hz (s₀, 1), by simp [MonoidHom.mem_ker, Pi.one_def]⟩
  left_inv s := Subtype.ext (eq_of_restrict_eq_of_componentSign_eq hz
    (restrict_extendComponents hz _)
    (by simp [MonoidHom.mem_ker.mp s.property, Pi.one_def]))
  right_inv s₀ := restrict_extendComponents hz _
  map_mul' s t := map_mul restrict s.val t.val

@[simp]
theorem kerComponentSignEquiv_apply (s : (componentSign (H := H)).ker) :
    kerComponentSignEquiv hz s = restrict s.val :=
  (rfl)

@[simp]
theorem coe_kerComponentSignEquiv_symm_apply (s₀ : H.CoherentSigns) :
    ((kerComponentSignEquiv hz).symm s₀ : H.unpointed.CoherentSigns) =
      extendComponents hz (s₀, 1) :=
  (rfl)

omit [Fintype Basepoint] in
/-- **Coherent sign systems through the basepoints up to gauge.** When distinct basepoints lie in
distinct components of `Σ - α`, a coherent sign system through the basepoints is a gauge
transformation exactly when the characters of its restriction are trivial and it gives the
component of every basepoint the sign `1` at every generator. -/
theorem mem_range_coboundary_unpointed_iff_componentSign [Finite Basepoint]
    {s : H.unpointed.CoherentSigns} :
    s ∈ (coboundary H.unpointed).range ↔
      (∀ x, character x (restrict s) = 1) ∧ componentSign s = 1 := by
  rw [← mem_range_coboundary_iff]
  refine ⟨?_, fun ⟨⟨g, hg⟩, h⟩ => ⟨g, eq_of_restrict_eq_of_componentSign_eq hz ?_ ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, (restrict_coboundary (H := H) g).symm⟩, componentSign_coboundary (H := H) g⟩
  · rw [restrict_coboundary, hg]
  · rw [componentSign_coboundary, h]

omit [Fintype Basepoint] in
/-- When every generator is joined to `x` by a domain, the coherent sign systems through the
basepoints whose restriction has trivial character at `x` and which give the component of every
basepoint the sign `1` at `x` are the gauge transformations. -/
private theorem ker_prod_eq_range_coboundary_unpointed [Finite Basepoint] (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    (((character x).comp restrict).prod ((Pi.evalMonoidHom _ x).comp componentSign)).ker =
      (coboundary H.unpointed).range := by
  have := Fintype.ofFinite Basepoint
  ext s
  simp only [MonoidHom.mem_ker, mem_range_coboundary_unpointed_iff_componentSign hz,
    MonoidHom.prod_apply, Prod.mk_eq_one, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun y => ?_, funext fun y => ?_⟩, fun ⟨h₁, h₂⟩ =>
    ⟨h₁ x, congr_fun h₂ x⟩⟩
  · obtain ⟨D, hD⟩ := hx y
    -- Remove the copies of the components of the basepoints.
    rw [← character_eq_of_isDomainBetween _ (hD.sub_sum_smul_alphaComponentDomain _)
      (sub_sum_smul_alphaComponentDomain_apply_basepoint hz D), h₁]
  · obtain ⟨D, hD⟩ := hx y
    rw [← componentSign_eq_of_isDomainBetween s hD, h₂, Pi.one_apply]

/-- **Classification of coherent sign systems through the basepoints.** When distinct basepoints
lie in distinct components of `Σ - α` and every generator is joined to `x` by a domain, the
character at `x` of the restriction and the signs of the components of the basepoints at `x`
identify the coherent sign systems through the basepoints modulo gauge transformations with the
pairs of a character of the periodic domains with values in `ℤˣ` and a sign for each basepoint. -/
noncomputable def quotientRangeCoboundaryComponentSignEquiv (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) :
    H.unpointed.CoherentSigns ⧸ (coboundary H.unpointed).range ≃*
      AddChar H.periodicDomains ℤˣ × (Basepoint → ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_prod_eq_range_coboundary_unpointed hz x hx).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun p =>
      ⟨extendComponents hz (ofCharacter (Classical.arbitrary _) p.1, p.2), by simp⟩)

@[simp]
theorem quotientRangeCoboundaryComponentSignEquiv_mk (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (s : H.unpointed.CoherentSigns) :
    quotientRangeCoboundaryComponentSignEquiv hz x hx (QuotientGroup.mk s) =
      (character x (restrict s), componentSign s x) := by
  rw [quotientRangeCoboundaryComponentSignEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact (TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ s).trans (by simp)

/-- The inverse of the classification sends a character `ψ` and signs `ε` to the class of the
extension through the basepoints of the coherent sign system `ofCharacter r ψ`, for any reference
domains `r`, with the signs `ε` for the components. -/
theorem quotientRangeCoboundaryComponentSignEquiv_symm_apply (x : H.Generator)
    (hx : ∀ y, ∃ D, H.IsDomainBetween x y D) (r : H.ReferenceDomains)
    (p : AddChar H.periodicDomains ℤˣ × (Basepoint → ℤˣ)) :
    (quotientRangeCoboundaryComponentSignEquiv hz x hx).symm p =
      QuotientGroup.mk (extendComponents hz (ofCharacter r p.1, p.2)) := by
  rw [MulEquiv.symm_apply_eq, quotientRangeCoboundaryComponentSignEquiv_mk]
  simp

/-- **The sign of the whole surface.** When every region lies in the component of `Σ - α` of
exactly one basepoint, the whole surface is the sum of the domains of these components, and its
sign is the product of their signs. -/
theorem surfaceSign_eq_prod_componentSign
    (hcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z)) (x : H.Generator) :
    surfaceSign s x = ∏ z, componentSign s x z := by
  rw [surfaceSign_apply, ← sum_alphaComponentDomain_basepoint hz hcover]
  simpa using sign_sum_zsmul s x univ 1 fun z => (H.mem_periodicDomains_unpointed_iff x).mpr
    (H.isDomainBetween_alphaComponentDomain x (H.basepoint z))

end Components

end CoherentSigns

end HeegaardRegionSystem

end TauCeti
