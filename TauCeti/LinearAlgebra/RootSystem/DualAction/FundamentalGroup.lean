/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.DualAction
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# The action on the algebraic fundamental group of a root datum

Let `P` be an integral root datum with cocharacter lattice `N`, and let `Γ` act on it by
`μ : Γ →* P.Aut`. The coweight representation `P.dualGaloisRepresentation μ` permutes the coroots,
so it induces an action of `Γ` on the **algebraic fundamental group** `N ⧸ ℤΦ^∨`. For the root datum
of a reductive group over a field and `Γ` its absolute Galois group, this is Borovoi's fundamental
group `π₁(G)` with its Galois action. The action and the projection from cocharacters are defined
for a root pairing over any commutative ring `R`, with the `R`-span of the coroots in place of
`ℤΦ^∨`.

The Weyl group acts trivially on `N ⧸ ℤΦ^∨`, so this action only depends on `μ` up to the Weyl
group. In particular a reductive group and its quasi-split inner form have the same algebraic
fundamental group with Galois action.

## Main definitions

* `RootPairing.fundamentalGroupRepresentation P μ`: the action of `Γ` on `N ⧸ RΦ^∨`.
* `RootPairing.fundamentalGroupMk P μ`: the projection `N → N ⧸ RΦ^∨` as an intertwining map.
* `RootPairing.Hom.fundamentalGroupMap f`: the map of algebraic fundamental groups induced by a
  morphism `f` of root pairings.
* `RootPairing.Equiv.fundamentalGroupEquiv e`: the isomorphism of algebraic fundamental groups
  induced by an equivalence `e` of root data.

## Main results

* `RootPairing.fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem`: actions which differ by
  Weyl-group elements induce the same representation.
* `RootPairing.Hom.exact_mkQ_comp_fundamentalGroupMap`: if `L → N₂ → N` is exact for the coweight
  map `N₂ → N` of a morphism, then the image of `L` is the kernel of the map of algebraic
  fundamental groups.
* `RootPairing.Hom.mkQ_comp_injective`: if moreover `L → N₂` is injective, there are finitely many
  roots and `N₂` is torsion-free, then `L` maps injectively to the algebraic fundamental group.
* `RootPairing.Hom.fundamentalGroupMap_fundamentalGroupRepresentation`: the map induced by a
  morphism which intertwines two actions intertwines the actions on the algebraic fundamental
  groups.
* `RootPairing.Equiv.fundamentalGroupEquiv_eq_refl_of_mem_weylGroup`: the Weyl group acts trivially
  on the algebraic fundamental group.
* `RootPairing.Equiv.fundamentalGroupEquiv_fundamentalGroupRepresentation`: an equivalence of root
  data under which two actions correspond up to the Weyl group, as for an inner twisting,
  intertwines the actions on the algebraic fundamental groups.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
-/

public section

open Representation

namespace RootPairing

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Monoid Γ]

section

variable {R : Type*} [CommRing R] [Module R M] [Module R N] (P : RootPairing ι R M N)
  (μ : Γ →* P.Aut)

/-- **The action on the algebraic fundamental group** `N ⧸ RΦ^∨` of a root pairing over `R`, for
instance of a root datum over `R = ℤ`, induced by an action `μ` on the root pairing. -/
noncomputable def fundamentalGroupRepresentation : Representation R Γ (N ⧸ P.corootSpan R) :=
  (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
    (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).quotient

/-- The action on the algebraic fundamental group is the quotient of the coweight representation by
the coroot subrepresentation. -/
theorem fundamentalGroupRepresentation_eq_quotient :
    P.fundamentalGroupRepresentation μ = (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
      (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).quotient :=
  (rfl)

/-- An element of `Γ` acts on the class of a cocharacter through any representative. -/
@[simp]
theorem fundamentalGroupRepresentation_mk (σ : Γ) (x : N) :
    P.fundamentalGroupRepresentation μ σ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.dualGaloisRepresentation μ σ x) := by
  rw [fundamentalGroupRepresentation]
  -- The submodule underlying the coroot subrepresentation is `P.corootSpan R` by definition.
  exact Subrepresentation.quotient_apply_mk _ σ x

/-- The action on the algebraic fundamental group of an action restricted along `f` is the
restricted action. -/
@[simp]
theorem fundamentalGroupRepresentation_comp {Γ' : Type*} [Monoid Γ'] (f : Γ' →* Γ) :
    P.fundamentalGroupRepresentation (μ.comp f) = (P.fundamentalGroupRepresentation μ).comp f :=
  MonoidHom.ext fun σ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, MonoidHom.comp_apply,
      fundamentalGroupRepresentation_mk, dualGaloisRepresentation_comp]

/-- The projection from cocharacters to the algebraic fundamental group, as an intertwining map. -/
noncomputable def fundamentalGroupMk :
    (P.dualGaloisRepresentation μ).IntertwiningMap (P.fundamentalGroupRepresentation μ) :=
  (P.corootSubrepresentation (P.dualGaloisRepresentation μ)
    (P.mapsTo_dualGaloisRepresentation_range_coroot μ)).mkQ

/-- The projection to the algebraic fundamental group is the quotient map on underlying
modules. -/
@[simp]
theorem toLinearMap_fundamentalGroupMk :
    (P.fundamentalGroupMk μ).toLinearMap = (P.corootSpan R).mkQ := by
  rw [fundamentalGroupMk]
  -- The submodule underlying the coroot subrepresentation is `P.corootSpan R` by definition.
  exact Subrepresentation.toLinearMap_mkQ _

/-- The projection to the algebraic fundamental group sends a cocharacter to its class. -/
@[simp]
theorem fundamentalGroupMk_apply (x : N) :
    P.fundamentalGroupMk μ x = Submodule.Quotient.mk x :=
  congr($(P.toLinearMap_fundamentalGroupMk μ) x)

/-- The projection to the algebraic fundamental group is surjective. -/
theorem fundamentalGroupMk_surjective : Function.Surjective (P.fundamentalGroupMk μ) := by
  rw [fundamentalGroupMk]
  exact Subrepresentation.mkQ_surjective _

end

/-! ### The map induced by a morphism -/

namespace Hom

variable {ι₂ R M₂ N₂ : Type*} [CommRing R] [Module R M] [Module R N] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N₂] [Module R N₂] {P : RootPairing ι R M N}
  {Q : RootPairing ι₂ R M₂ N₂} (f : P.Hom Q)

/-- **The map of algebraic fundamental groups induced by a morphism of root pairings** `f : P → Q`.
It is induced by the contravariant coweight map, so it goes from the algebraic fundamental group of
`Q` to that of `P`. For the morphism given by a surjection `Gt → G` of reductive groups with central
kernel, `P` is the root datum of `G`, and this is the map `π₁(Gt) → π₁(G)`. -/
def fundamentalGroupMap : (N₂ ⧸ Q.corootSpan R) →ₗ[R] N ⧸ P.corootSpan R :=
  Submodule.mapQ _ _ f.coweightMap fun _ ↦ f.coweightMap_mem_corootSpan

/-- The induced map sends the class of a coweight to the class of its image. -/
@[simp]
theorem fundamentalGroupMap_mk (y : N₂) :
    f.fundamentalGroupMap (Submodule.Quotient.mk y) = Submodule.Quotient.mk (f.coweightMap y) :=
  (rfl)

/-- The identity morphism induces the identity on the algebraic fundamental group. -/
@[simp]
theorem fundamentalGroupMap_id : (Hom.id P).fundamentalGroupMap = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp [Hom.id]

/-- The map of algebraic fundamental groups induced by a composite is the composite of the induced
maps, in the opposite order. -/
@[simp]
theorem fundamentalGroupMap_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N₃] [Module R N₃] {S : RootPairing ι₃ R M₃ N₃} (g : Q.Hom S) (f : P.Hom Q) :
    (g.comp f).fundamentalGroupMap = f.fundamentalGroupMap ∘ₗ g.fundamentalGroupMap :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp [Hom.comp]

/-- A morphism which is surjective on coweights is surjective on algebraic fundamental groups. -/
theorem fundamentalGroupMap_surjective (hf : Function.Surjective f.coweightMap) :
    Function.Surjective f.fundamentalGroupMap := by
  rw [← LinearMap.range_eq_top, fundamentalGroupMap, Submodule.range_mapQ,
    LinearMap.range_eq_top.mpr hf, Submodule.map_top, Submodule.range_mkQ]

/-- The kernel of the induced map consists of the classes of the coweights in the kernel of the
coweight map. -/
theorem ker_fundamentalGroupMap :
    LinearMap.ker f.fundamentalGroupMap =
      (LinearMap.ker f.coweightMap).map (Q.corootSpan R).mkQ := by
  rw [fundamentalGroupMap, Submodule.ker_mapQ, ← f.map_coweightMap_corootSpan R,
    LinearMap.restrictScalars_self, Submodule.comap_map_eq, Submodule.map_sup,
    Submodule.mkQ_map_self, bot_sup_eq]

/-- For finitely many roots and torsion-free coweights, no nonzero combination of coroots is in the
kernel of the coweight map of a morphism. -/
theorem disjoint_ker_coweightMap_corootSpan [Finite ι₂] [HasUniqueDiv N₂] :
    Disjoint (LinearMap.ker f.coweightMap) (Q.corootSpan R) := by
  rw [← f.flip_weightMap, ← rootSpan_flip]
  exact (Q.flip.disjoint_rootSpan_corootKer.mono_right <|
    (LinearMap.ker_le_comap _).trans f.flip.comap_corootKer.le).symm

variable {L : Type*} [AddCommGroup L] [Module R L] {j : L →ₗ[R] N₂}

/-- If `L → N₂ → N` is exact for the coweight map `N₂ → N` of a morphism, then so is the sequence
`L → N₂ ⧸ RΦ₂^∨ → N ⧸ RΦ^∨` of algebraic fundamental groups. -/
theorem exact_mkQ_comp_fundamentalGroupMap (h : Function.Exact j f.coweightMap) :
    Function.Exact ((Q.corootSpan R).mkQ ∘ₗ j) f.fundamentalGroupMap := by
  rw [LinearMap.exact_iff] at h ⊢
  rw [ker_fundamentalGroupMap, h, LinearMap.range_comp]

/-- For finitely many roots and torsion-free coweights, an injective map `L → N₂` into the kernel of
the coweight map of a morphism remains injective after the projection to the algebraic fundamental
group. -/
theorem mkQ_comp_injective [Finite ι₂] [HasUniqueDiv N₂] (hj : Function.Injective j)
    (h : ∀ x, f.coweightMap (j x) = 0) : Function.Injective ((Q.corootSpan R).mkQ ∘ₗ j) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ hj ?_
  rw [map_zero]
  exact Submodule.disjoint_def.mp f.disjoint_ker_coweightMap_corootSpan _ (h x)
    ((Submodule.Quotient.mk_eq_zero _).mp hx)

/-- A morphism which intertwines two actions on weights induces a map of algebraic fundamental
groups which intertwines the induced actions. -/
theorem fundamentalGroupMap_fundamentalGroupRepresentation {μ : Γ →* P.Aut} {ν : Γ →* Q.Aut}
    {σ : Γ} (h : ∀ x, f.weightMap (μ σ • x) = ν σ • f.weightMap x) (c : N₂ ⧸ Q.corootSpan R) :
    f.fundamentalGroupMap (Q.fundamentalGroupRepresentation ν σ c) =
      P.fundamentalGroupRepresentation μ σ (f.fundamentalGroupMap c) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [fundamentalGroupRepresentation_mk, fundamentalGroupMap_mk, fundamentalGroupMap_mk,
    fundamentalGroupRepresentation_mk, f.coweightMap_dualGaloisRepresentation h]

end Hom

variable {P : RootPairing ι ℤ M N}

namespace Equiv

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootPairing ι₂ ℤ M₂ N₂}

/-- **The isomorphism of algebraic fundamental groups induced by an equivalence of root data.** It
is induced by the map `N ≃ N₂` on cocharacters, the inverse of the contravariant coweight map. -/
noncomputable def fundamentalGroupEquiv (e : P.Equiv Q) :
    (N ⧸ P.corootSpan ℤ) ≃ₗ[ℤ] N₂ ⧸ Q.corootSpan ℤ :=
  Submodule.Quotient.equiv _ _ e.coweightEquiv.symm <| by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun y hy ↦ ?_) fun y hy ↦
      ⟨e.coweightEquiv y, ?_, e.coweightEquiv.symm_apply_apply y⟩
    · simpa only [inv_coweightMap, Submodule.mem_comap] using
        (Equiv.symm P Q e).toHom.coweightMap_mem_corootSpan hy
    · simpa only [coweightEquiv_apply, SetLike.mem_coe] using e.toHom.coweightMap_mem_corootSpan hy

/-- The isomorphism of algebraic fundamental groups sends the class of a cocharacter `y` to the
class of its image. -/
@[simp]
theorem fundamentalGroupEquiv_mk (e : P.Equiv Q) (y : N) :
    e.fundamentalGroupEquiv (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (e.coweightEquiv.symm y) :=
  (rfl)

/-- The inverse isomorphism of algebraic fundamental groups sends the class of a cocharacter `y` to
the class of its image under the contravariant coweight map. -/
@[simp]
theorem fundamentalGroupEquiv_symm_mk (e : P.Equiv Q) (y : N₂) :
    e.fundamentalGroupEquiv.symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (e.coweightEquiv y) := by
  rw [LinearEquiv.symm_apply_eq, fundamentalGroupEquiv_mk, LinearEquiv.symm_apply_apply]

/-- The map of algebraic fundamental groups induced by the morphism underlying an equivalence is the
inverse of the isomorphism induced by the equivalence. -/
@[simp]
theorem fundamentalGroupMap_toHom (e : P.Equiv Q) :
    e.toHom.fundamentalGroupMap = e.fundamentalGroupEquiv.symm.toLinearMap :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by simp

/-- The identity equivalence induces the identity on the algebraic fundamental group. -/
@[simp]
theorem fundamentalGroupEquiv_id :
    (Equiv.id P).fundamentalGroupEquiv = LinearEquiv.refl ℤ (N ⧸ P.corootSpan ℤ) := by
  refine LinearEquiv.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [fundamentalGroupEquiv_mk, LinearEquiv.refl_apply]
  exact congrArg _ ((LinearEquiv.symm_apply_eq _).mpr (by simp))

/-- The isomorphism of algebraic fundamental groups of a composite is the composite of the
isomorphisms. -/
@[simp]
theorem fundamentalGroupEquiv_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [AddCommGroup N₃]
    {S : RootPairing ι₃ ℤ M₃ N₃} (e : P.Equiv Q) (f : Q.Equiv S) :
    (Equiv.comp f e).fundamentalGroupEquiv =
      e.fundamentalGroupEquiv.trans f.fundamentalGroupEquiv := by
  refine LinearEquiv.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [LinearEquiv.trans_apply, fundamentalGroupEquiv_mk, fundamentalGroupEquiv_mk,
    fundamentalGroupEquiv_mk, coweightEquiv_comp, LinearEquiv.trans_symm, LinearEquiv.trans_apply]

/-- The isomorphism of algebraic fundamental groups of the inverse equivalence is the inverse
isomorphism. -/
@[simp]
theorem fundamentalGroupEquiv_symm (e : P.Equiv Q) :
    (Equiv.symm P Q e).fundamentalGroupEquiv = e.fundamentalGroupEquiv.symm := by
  refine LinearEquiv.ext fun c ↦ (LinearEquiv.symm_apply_eq _).mpr ?_ |>.symm
  rw [← LinearEquiv.trans_apply, ← fundamentalGroupEquiv_comp, self_comp_symm,
    fundamentalGroupEquiv_id, LinearEquiv.refl_apply]

/-- **The Weyl group acts trivially on the algebraic fundamental group.** -/
theorem fundamentalGroupEquiv_eq_refl_of_mem_weylGroup {w : P.Aut} (hw : w ∈ P.weylGroup) :
    fundamentalGroupEquiv w = LinearEquiv.refl ℤ (N ⧸ P.corootSpan ℤ) := by
  refine LinearEquiv.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hw' : autFlip P w ∈ P.flip.weylGroup := autFlip_mem_weylGroup hw
  rw [fundamentalGroupEquiv_mk, LinearEquiv.refl_apply, ← autFlip_smul_coweight, ← rootSpan_flip,
    ← Subgroup.mk_smul _ hw', weylGroup.mk_rootSpan_smul]

/-- **An inner twisting identifies the actions on the algebraic fundamental groups**: if the action
`ν` on `Q` and the action `μ` on `P` correspond under `e` up to the Weyl group, then `e` induces an
isomorphism of algebraic fundamental groups commuting with the actions. -/
theorem fundamentalGroupEquiv_fundamentalGroupRepresentation (e : P.Equiv Q) {μ : Γ →* P.Aut}
    {ν : Γ →* Q.Aut} {σ : Γ} (h : ν σ * (e.autCongr (μ σ))⁻¹ ∈ Q.weylGroup)
    (c : N ⧸ P.corootSpan ℤ) :
    e.fundamentalGroupEquiv (P.fundamentalGroupRepresentation μ σ c) =
      Q.fundamentalGroupRepresentation ν σ (e.fundamentalGroupEquiv c) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [fundamentalGroupRepresentation_mk, fundamentalGroupEquiv_mk, fundamentalGroupEquiv_mk,
    fundamentalGroupRepresentation_mk, dualGaloisRepresentation_apply,
    dualGaloisRepresentation_apply]
  -- The action of `ν σ` on cocharacters is that of `μ σ`, transported along `e`, followed by an
  -- element of the Weyl group.
  have hy := (Equiv.symm Q.flip P.flip e.flip).autCongr_smul (dualGaloisAction μ σ) y
  have hσ : dualGaloisAction ν σ =
      ((⟨_, e.autFlip_mul_inv_mem_weylGroup h⟩ : Q.flip.weylGroup) : Q.flip.Aut) *
        (Equiv.symm Q.flip P.flip e.flip).autCongr (dualGaloisAction μ σ) := by
    rw [dualGaloisAction_apply, dualGaloisAction_apply, inv_mul_cancel_right]
  rw [weightEquiv_symm_flip] at hy
  rw [hσ, mul_smul, ← Subgroup.smul_def, hy, ← rootSpan_flip, weylGroup.mk_rootSpan_smul]

end Equiv

/-- **Inner twisting does not change the action on the algebraic fundamental group**: two actions
which differ by Weyl-group elements, such as the Galois actions on the root datum of a reductive
group and of its quasi-split inner form, induce the same representation. -/
theorem fundamentalGroupRepresentation_eq_of_forall_mul_inv_mem {μ ν : Γ →* P.Aut}
    (h : ∀ σ, μ σ * (ν σ)⁻¹ ∈ P.weylGroup) :
    P.fundamentalGroupRepresentation μ = P.fundamentalGroupRepresentation ν := by
  refine MonoidHom.ext fun σ ↦ LinearMap.ext fun c ↦ ?_
  simpa using ((Equiv.id P).fundamentalGroupEquiv_fundamentalGroupRepresentation (μ := ν) (ν := μ)
    (by simpa using h σ) c).symm

end RootPairing
