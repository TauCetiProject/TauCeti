/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.ClassMap
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The five-term exact sequence of a central extension

For a central extension `S : 1 → A → E → G → 1` the sequence

`H₂(E, ℤ) → H₂(G, ℤ) → A → Eᵃᵇ → Gᵃᵇ → 0`

is exact. The first map is induced by the projection `E → G`, the second is the class map
`τ_E` of `S` (`GroupExtension.classMap`, which sends the class of a `2`-cycle `∑ nᵢ [gᵢ | hᵢ]` to
`∑ nᵢ f(gᵢ, hᵢ)` for the factor set `f` of a section), and the last two are induced on
abelianizations by the inclusion `A → E` and the projection `E → G`. No finiteness is assumed.

The tail `A → Eᵃᵇ → Gᵃᵇ → 0` is exact for an arbitrary group extension, with a nonabelian kernel
written multiplicatively; centrality is used only at `H₂(G, ℤ)` and at `A`. For a *stem*
extension, one whose kernel lies in the commutator subgroup `[E, E]`, the class map is onto and
`Eᵃᵇ → Gᵃᵇ` is an isomorphism.

## Main results

* `GroupExtension.range_map_rightHom_eq_ker_classMap`: exactness at `H₂(G, ℤ)`.
* `GroupExtension.range_classMap_eq_ker_abelianizationOf_comp_inl`: exactness at `A`.
* `GroupExtension.range_abelianizationOf_comp_inl_eq_ker_abelianizationMap_rightHom`:
  exactness at `Eᵃᵇ`. That `Eᵃᵇ → Gᵃᵇ` is onto is `Group.Abelianization.map_surjective` applied
  to `S.rightHom_surjective`.
* `GroupExtension.classMap_surjective_of_le_commutator` and
  `GroupExtension.abelianizationMap_rightHom_bijective_of_le_commutator`: the class map of a
  central stem extension is onto, and `Eᵃᵇ → Gᵃᵇ` is bijective for a stem extension.

## Implementation notes

The proofs work with inhomogeneous chains. Write `e = d(e) σ(π e)` with `d(e) ∈ A` for a section
`σ`; pulled back along `π : E → G`, the factor set of `σ` is the coboundary of `d`, so the class
map vanishes on the image of `H₂(E, ℤ)`. Conversely, a `2`-cycle `z` of `G` with `τ_E z = 0`
lifts to the chain `∑ nᵢ ([σ gᵢ | σ hᵢ] - [f(gᵢ, hᵢ) | σ(gᵢ hᵢ)])` of `E`, whose boundary is
`-∑ nᵢ [f(gᵢ, hᵢ)]`; as `∑ nᵢ f(gᵢ, hᵢ) = 0`, this is the boundary of a chain of the kernel, and
correcting by it gives a `2`-cycle of `E` whose image differs from `z` by a boundary. At `A`, an
element `a` with `[a] = 0` in `Eᵃᵇ` has `[a] = d W` for a `2`-chain `W` of `E`, and the image of
`W` in `G`, corrected by `[1 | 1]`, is a `2`-cycle with class map value `a`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter VII, §6, Corollary 6.4 (the five-term exact sequence in homology).
* C. Löh, *Group Cohomology*, lecture notes (2019), Theorem 3.2.12 and Proposition 3.2.13.
* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1, for the class map as the middle map.
-/

public section

open CategoryTheory Finsupp groupHomology TauCeti.groupHomology TauCeti.GroupExtension

namespace GroupExtension

section Abelianization

variable {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)

/-- **Exactness of the five-term sequence at `Eᵃᵇ`.** For a group extension
`1 → N → E → G → 1`, an element of `Eᵃᵇ` maps to `1` in `Gᵃᵇ` exactly when it is the class of an
element of `N`. The kernel need not be central or commutative. -/
theorem range_abelianizationOf_comp_inl_eq_ker_abelianizationMap_rightHom :
    (Group.Abelianization.of.comp S.inl).range = (Group.Abelianization.map S.rightHom).ker := by
  rw [← Group.Abelianization.map_ker_eq_ker_map _ S.rightHom_surjective,
    ← S.range_inl_eq_ker_rightHom, MonoidHom.range_comp]

/-- For a stem extension `1 → N → E → G → 1`, that is one with `N ≤ [E, E]`, the projection
induces an isomorphism `Eᵃᵇ ≃ Gᵃᵇ`. -/
theorem abelianizationMap_rightHom_bijective_of_le_commutator
    (hS : S.inl.range ≤ commutator E) :
    Function.Bijective (Group.Abelianization.map S.rightHom) := by
  refine ⟨?_, Group.Abelianization.map_surjective S.rightHom_surjective⟩
  rw [← MonoidHom.ker_eq_bot_iff,
    ← range_abelianizationOf_comp_inl_eq_ker_abelianizationMap_rightHom, eq_bot_iff]
  rintro _ ⟨n, rfl⟩
  rw [Subgroup.mem_bot, MonoidHom.comp_apply, Group.Abelianization.of_eq_one_iff]
  exact hS ⟨n, rfl⟩

end Abelianization

section Homology

variable {A : Type*} {E G : Type} [CommGroup A] [Group E] [Group G] {S : GroupExtension A E G}

private theorem factorSetFun_rightHom (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    {d : E → A} (hd : ∀ e, e = S.inl (d e) * σ (S.rightHom e)) (e e' : E) :
    factorSetFun σ (S.rightHom e, S.rightHom e') = (d e)⁻¹ * (d e')⁻¹ * d (e * e') := by
  have hσ (e : E) : σ (S.rightHom e) = (S.inl (d e))⁻¹ * e := by
    rw [eq_inv_mul_iff_mul_eq, ← hd]
  have hc : Commute e (S.inl (d e'))⁻¹ :=
    Commute.inv_right (Subgroup.mem_center_iff.mp (hS ⟨d e', rfl⟩) e)
  apply S.inl_injective
  rw [inl_factorSetFun, ← map_mul S.rightHom, hσ, hσ, hσ]
  simp only [map_mul, map_inv]
  rw [mul_assoc (S.inl (d e))⁻¹ e, ← mul_assoc e, hc.eq]
  group

/-- With `e = d(e) σ(π e)` for a central extension, `f(1, 1) * d(inl a) = a`. -/
private theorem factorSetFun_one_one_mul (hS : S.inl.range ≤ Subgroup.center E) (σ : S.Section)
    {d : E → A} (hd : ∀ e, e = S.inl (d e) * σ (S.rightHom e)) (a : A) :
    factorSetFun σ (1, 1) * d (S.inl a) = a := by
  apply S.inl_injective
  have hc := Subgroup.mem_center_iff.mp (hS ⟨d (S.inl a), rfl⟩) (σ 1)
  have ha := hd (S.inl a)
  rw [S.rightHom_inl] at ha
  rw [map_mul, inl_factorSetFun, mul_one, mul_inv_cancel_right, hc, ← ha]

private theorem evalFactorSet_mapDomain_rightHom (hS : S.inl.range ≤ Subgroup.center E)
    (σ : S.Section) {d : E → A} (hd : ∀ e, e = S.inl (d e) * σ (S.rightHom e))
    (c : E × E →₀ ℤ) :
    S.evalFactorSet ℤ σ (mapDomain (Prod.map S.rightHom S.rightHom) c) =
      -linearCombination ℤ (fun e ↦ Additive.ofMul (d e)) (d₂₁ (Rep.trivial ℤ E ℤ) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, hx, hy, map_add, map_add, neg_add]
  | single p n =>
    obtain ⟨e, e'⟩ := p
    rw [mapDomain_single, Prod.map_apply, evalFactorSet_single, d₂₁_single,
      factorSetFun_rightHom hS σ hd]
    simp only [map_sub, map_add, linearCombination_single, Representation.trivial_apply,
      ofMul_mul, ofMul_inv]
    module

/-- Read in `Eᵃᵇ`, the factor set of a section `σ` is the coboundary of `g ↦ [σ g]`. -/
private theorem abelianizationOf_inl_evalFactorSet (σ : S.Section) (c : G × G →₀ ℤ) :
    (Group.Abelianization.of.comp S.inl).toAdditive.toIntLinearMap (S.evalFactorSet ℤ σ c) =
      linearCombination ℤ (fun g ↦ Additive.ofMul (Group.Abelianization.of (σ g)))
        (d₂₁ (Rep.trivial ℤ G ℤ) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single p n =>
    obtain ⟨g, h⟩ := p
    rw [evalFactorSet_single, d₂₁_single]
    simp only [map_smul, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      toMul_ofMul, MonoidHom.coe_comp, Function.comp_apply, inl_factorSetFun, map_mul, map_inv,
      ofMul_mul, ofMul_inv, smul_add, smul_neg, Representation.trivial_apply, map_add, map_sub,
      linearCombination_single]
    module

/-- The lift `[σ g | σ h] - [f(g, h) | σ(gh)]` of a `2`-chain of `G` to `E`, where `f` is the
factor set of the section `σ`. -/
private noncomputable def liftChain (σ : S.Section) : (G × G →₀ ℤ) →ₗ[ℤ] (E × E →₀ ℤ) :=
  linearCombination ℤ fun p ↦
    single (σ p.1, σ p.2) 1 - single (S.inl (factorSetFun σ p), σ (p.1 * p.2)) 1

private theorem d₂₁_liftChain (σ : S.Section) (c : G × G →₀ ℤ) :
    d₂₁ (Rep.trivial ℤ E ℤ) (liftChain σ c) =
      mapDomain σ (d₂₁ (Rep.trivial ℤ G ℤ) c) - mapDomain (S.inl ∘ factorSetFun σ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mapDomain_add, mapDomain_add]; abel
  | single p n =>
    obtain ⟨g, h⟩ := p
    have hgh := section_mul σ g h
    rw [liftChain, linearCombination_single, map_smul, map_sub, d₂₁_single, d₂₁_single, d₂₁_single]
    simp only [Representation.trivial_apply, ← hgh, mapDomain_add, mapDomain_sub,
      mapDomain_single, Function.comp_apply, smul_sub, smul_add, smul_single, smul_eq_mul, mul_one]
    abel

private theorem mapDomain_rightHom_liftChain (σ : S.Section) (c : G × G →₀ ℤ) :
    mapDomain (Prod.map S.rightHom S.rightHom) (liftChain σ c) =
      c - mapDomain (fun p ↦ ((1 : G), p.1 * p.2)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mapDomain_add, hx, hy, mapDomain_add]; abel
  | single p n =>
    rw [liftChain, linearCombination_single, smul_sub, mapDomain_sub, smul_single, smul_single,
      mapDomain_single, mapDomain_single, mapDomain_single]
    simp

/-- A `2`-cycle of `G` on which the class map vanishes comes from a `2`-cycle of `E`. -/
private theorem H2π_mem_range_map_rightHom
    {φ : Rep.trivial ℤ E ℤ ⟶ Rep.res S.rightHom (Rep.trivial ℤ G ℤ)} (hφ : φ.hom (1 : ℤ) = 1)
    (z : cycles₂ (Rep.trivial ℤ G ℤ))
    (hz : S.evalFactorSet ℤ S.surjInvRightHom (z : G × G →₀ ℤ) = 0) :
    H2π (Rep.trivial ℤ G ℤ) z ∈ LinearMap.range (map S.rightHom φ 2).hom := by
  set σ := S.surjInvRightHom
  -- the factor set of `z` is a boundary of the kernel, read in `E` as the subgroup `S.inl.range`
  set κ : A →* S.inl.range := S.inl.rangeRestrict
  have hb : mapDomain (κ ∘ factorSetFun σ) (z : G × G →₀ ℤ) ∈
      boundaries₁ (Rep.trivial ℤ S.inl.range ℤ) := by
    rw [mem_boundaries₁_trivial_int_iff, linearCombination_mapDomain]
    have := apply_linearCombination ℤ (Group.Abelianization.of.comp κ).toAdditive.toIntLinearMap
      (fun p ↦ Additive.ofMul (factorSetFun σ p)) (z : G × G →₀ ℤ)
    rw [← evalFactorSet_eq_linearCombination, hz, map_zero] at this
    exact this.symm
  obtain ⟨w, hw⟩ := hb
  set W := mapDomain (Prod.map S.inl.range.subtype S.inl.range.subtype) w
  have hZ : liftChain σ z + W ∈ cycles₂ (Rep.trivial ℤ E ℤ) := by
    rw [cycles₂, LinearMap.mem_ker, map_add, d₂₁_liftChain, LinearMap.mem_ker.1 z.property,
      d₂₁_trivial_mapDomain, hw, ← mapDomain_comp]
    simp [Function.comp_def, κ]
  refine ⟨H2π _ ⟨_, hZ⟩, ?_⟩
  rw [H2π_comp_map_apply, H2π_eq_iff]
  -- the image of the lift differs from `z` by a cycle supported on `{1} × G`
  have key : (mapCycles₂ S.rightHom φ ⟨_, hZ⟩ : G × G →₀ ℤ) - z =
      mapDomain (fun g ↦ ((1 : G), g))
        (mapDomain (fun _ ↦ (1 : G)) w - mapDomain (fun p ↦ p.1 * p.2) (z : G × G →₀ ℤ)) := by
    rw [coe_mapCycles₂, chainsMap₂_trivial_hom_apply _ hφ, mapDomain_add,
      mapDomain_rightHom_liftChain,
      mapDomain_sub, ← mapDomain_comp, ← mapDomain_comp, ← mapDomain_comp]
    have h1 : Prod.map S.rightHom S.rightHom ∘ Prod.map S.inl.range.subtype S.inl.range.subtype =
        (fun g ↦ ((1 : G), g)) ∘ fun _ ↦ (1 : G) := by
      funext ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩
      simp
    rw [h1]
    simp only [Function.comp_def]
    abel
  rw [key, mapDomain_one_prod_mem_boundaries₂_iff, ← key]
  exact sub_mem (mapCycles₂ S.rightHom φ ⟨_, hZ⟩).property z.property

variable (S) in
/-- **Exactness of the five-term sequence at `H₂(G, ℤ)`.** For a central extension
`1 → A → E → G → 1`, a class of `H₂(G, ℤ)` comes from `H₂(E, ℤ)` exactly when the class map
`τ_E : H₂(G, ℤ) → A` kills it. The map `H₂(E, ℤ) → H₂(G, ℤ)` is induced by the projection and
the identity of the trivial coefficients `ℤ`, given as a coefficient map `φ` with `φ 1 = 1`. -/
theorem range_map_rightHom_eq_ker_classMap (hS : S.inl.range ≤ Subgroup.center E)
    (φ : Rep.trivial ℤ E ℤ ⟶ Rep.res S.rightHom (Rep.trivial ℤ G ℤ)) (hφ : φ.hom (1 : ℤ) = 1) :
    LinearMap.range (map S.rightHom φ 2).hom = LinearMap.ker (S.classMap ℤ hS) := by
  choose d hd using S.surjInvRightHom.exists_eq_inl_mul_section
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using H2_induction_on with | h z => ?_
    rw [LinearMap.mem_ker, H2π_comp_map_apply, S.classMap_H2π hS S.surjInvRightHom,
      coe_mapCycles₂, chainsMap₂_trivial_hom_apply _ hφ, evalFactorSet_mapDomain_rightHom hS _ hd,
      LinearMap.mem_ker.1 z.property, map_zero, neg_zero]
  · intro x hx
    induction x using H2_induction_on with | h z => ?_
    rw [LinearMap.mem_ker, S.classMap_H2π hS S.surjInvRightHom] at hx
    exact H2π_mem_range_map_rightHom hφ z hx

/-- An element of `A` lies in the kernel of `A → Eᵃᵇ` exactly when its image in `E` lies in the
commutator subgroup. -/
private theorem mem_ker_abelianizationOf_comp_inl_iff {a : Additive A} :
    a ∈ LinearMap.ker (Group.Abelianization.of.comp S.inl).toAdditive.toIntLinearMap ↔
      S.inl a.toMul ∈ commutator E := by
  rw [LinearMap.mem_ker]
  simp

variable (S) in
/-- **Exactness of the five-term sequence at `A`.** For a central extension
`1 → A → E → G → 1`, an element of `A` is a value of the class map `τ_E : H₂(G, ℤ) → A` exactly
when it becomes trivial in the abelianization of `E`. -/
theorem range_classMap_eq_ker_abelianizationOf_comp_inl (hS : S.inl.range ≤ Subgroup.center E) :
    LinearMap.range (S.classMap ℤ hS) =
      LinearMap.ker (Group.Abelianization.of.comp S.inl).toAdditive.toIntLinearMap := by
  set σ := S.surjInvRightHom
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using H2_induction_on with | h z => ?_
    rw [S.classMap_H2π hS σ, LinearMap.mem_ker, abelianizationOf_inl_evalFactorSet,
      LinearMap.mem_ker.1 z.property, map_zero]
  · intro a ha
    choose d hd using σ.exists_eq_inl_mul_section
    rw [mem_ker_abelianizationOf_comp_inl_iff, ← Group.Abelianization.of_eq_one_iff,
      ← ofMul_eq_zero] at ha
    -- `[inl a]` is a boundary in `E`; push a bounding chain down to `G`
    obtain ⟨W, hW⟩ : single (S.inl a.toMul) (1 : ℤ) ∈ boundaries₁ (Rep.trivial ℤ E ℤ) := by
      rw [mem_boundaries₁_trivial_int_iff, linearCombination_single, one_smul, ha]
    have hz : single ((1 : G), (1 : G)) (1 : ℤ) - mapDomain (Prod.map S.rightHom S.rightHom) W ∈
        cycles₂ (Rep.trivial ℤ G ℤ) := by
      rw [cycles₂, LinearMap.mem_ker, map_sub, d₂₁_trivial_mapDomain, hW, mapDomain_single,
        S.rightHom_inl, d₂₁_single_one_fst, sub_self]
    refine ⟨H2π _ ⟨_, hz⟩, ?_⟩
    rw [S.classMap_H2π hS σ, map_sub, evalFactorSet_single,
      evalFactorSet_mapDomain_rightHom hS σ hd, hW, linearCombination_single, one_smul, one_smul,
      sub_neg_eq_add, ← ofMul_mul, factorSetFun_one_one_mul hS σ hd, ofMul_toMul]

variable (S) in
/-- For a central stem extension `1 → A → E → G → 1`, that is one with `A ≤ [E, E]`, the class
map `τ_E : H₂(G, ℤ) → A` is onto. -/
theorem classMap_surjective_of_le_commutator (hS : S.inl.range ≤ Subgroup.center E)
    (hS' : S.inl.range ≤ commutator E) : Function.Surjective (S.classMap ℤ hS) := by
  intro a
  have : a ∈ LinearMap.range (S.classMap ℤ hS) := by
    rw [range_classMap_eq_ker_abelianizationOf_comp_inl, mem_ker_abelianizationOf_comp_inl_iff]
    exact hS' ⟨_, rfl⟩
  exact LinearMap.mem_range.mp this

end Homology

end GroupExtension
