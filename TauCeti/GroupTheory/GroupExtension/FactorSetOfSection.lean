/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
public import TauCeti.GroupTheory.GroupExtension.Pullback
import TauCeti.Algebra.GroupAction.Trivial

/-!
# The factor set of a group extension with abelian kernel

`TauCeti.FactorSet.groupExtension` builds a group extension `1 → M → E_α → G → 1` out of a factor
set `α`. This file runs the construction backwards: an extension `S : GroupExtension M E G` with
abelian kernel, together with a set-theoretic section `σ` of its projection normalized by
`σ 1 = 1`, determines a factor set, and `S` is equivalent to the extension that factor set builds.
So every extension with abelian kernel *is* one of the twisted products, and — with
`TauCeti.FactorSet.nonempty_groupExtensionEquiv` for the converse direction — the classification of
such extensions is the classification of factor sets modulo coboundaries.

Two ingredients make the correspondence precise.

The action of `G` on `M` must be the one the extension itself provides. Conjugation in `E` moves
the copy of `M`, and because `M` is abelian this conjugation is trivial on the copy of `M`
(`TauCeti.GroupExtension.conjAct_inl`), hence depends only on the image in `G`
(`TauCeti.GroupExtension.conjAct_eq_of_rightHom_eq`); packaged as a homomorphism it is
`TauCeti.GroupExtension.conjActOfSection`, independent of the section used to write it down.
`GroupExtension.InducesAction S` (from `TauCeti.GroupTheory.GroupExtension.Basic`) says
that this conjugation is the ambient `MulDistribMulAction` of `G` on `M`; here it is shown
equivalent to `conjActOfSection` *being* that action
(`TauCeti.GroupExtension.inducesAction_iff_conjActOfSection_eq`). For a central extension the
conjugation is trivial (`GroupExtension.conjAct_eq_one_of_le_center`), so there
`InducesAction` holds exactly for the trivial action
(`GroupExtension.inducesAction_iff_smul_eq_self`).

The factor set itself measures the failure of the section to be a homomorphism:
`σ g * σ h * (σ (g * h))⁻¹` lies in the copy of `M`, and `TauCeti.GroupExtension.factorSetFun` is
its preimage. Changing the section changes the factor set by a coboundary
(`TauCeti.GroupExtension.isMulCoboundary₂_div`), so the class in `H²(G, M)` is an invariant of the
extension.

Only the descent of the conjugation action and the factor set itself need `M` abelian; the section
bookkeeping (`TauCeti.GroupExtension.factorSetFun`, `TauCeti.GroupExtension.normalizeSection`,
`TauCeti.GroupExtension.sectionDiff`) is stated for an arbitrary kernel.

## Main definitions

* `TauCeti.GroupExtension.conjActOfSection`: the action of `G` on an abelian kernel by conjugation.
* `TauCeti.GroupExtension.factorSet`: the factor set of a normalized section.
* `TauCeti.GroupExtension.normalizeSection`: any section, corrected to send `1` to `1`.
* `GroupExtension.evalFactorSet`: the factor set of a section, extended linearly to `2`-chains.
* `GroupExtension.conjugationAction`: the action of the quotient on the abelian kernel
  by conjugation by lifts.

## Main results

* `TauCeti.GroupExtension.inducesAction_iff_conjActOfSection_eq`: `InducesAction` holds exactly
  when the descended conjugation action is the ambient one, with
  `GroupExtension.InducesAction.conjActOfSection_eq_toMulAut` its forward implication.
* `TauCeti.GroupExtension.factorSet_monoidHomComp`: the factor set of a section transported along a
  homomorphism of extensions over `G` restricting to `f` on the kernels is the pushforward along
  `f` of the factor set of the section.
* `TauCeti.GroupExtension.section_mul`: `σ g * σ h = inl (α (g, h)) * σ (g * h)`, the defining
  property of the factor set.
* `GroupExtension.Section.inl_mul_section_mul_inl_mul_section`: the multiplication of an
  extension with an arbitrary kernel in the coordinates `inl m * σ g` of a section, twisted by
  conjugation by the section and by its factor set.
* `GroupExtension.Section.conjAct_mul_conjAct`: conjugation by a section is multiplicative up to
  conjugation by its factor set.
* `TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`: the extension is equivalent to the
  twisted product built from its factor set, and `TauCeti.GroupExtension.exists_factorSet` is the
  resulting existence statement for an arbitrary extension with abelian kernel.
* `TauCeti.GroupExtension.factorSet_canonicalSection`: reading the factor set off the twisted
  product built from `α`, using its canonical section, returns `α`.
* `TauCeti.GroupExtension.isMulCoboundary₂_div`: two normalized sections give factor sets that
  differ by a multiplicative `2`-coboundary.
* `GroupExtension.factorSetFun_pullbackSectionComap`: the factor set of the section that a pullback
  gets along a homomorphism `f` is the original factor set, read along `f`.
* `GroupExtension.Section.map_inl_factorSetFun`: a map of extensions that carries one section to
  another carries the factor set of the first to that of the second.
* `GroupExtension.Section.map_inl_factorSetFun_of_le_center`: a map of extensions into a central
  extension carries the factor set of a section to that of a target section, up to a coboundary.
* `GroupExtension.map_conjugationAction_smul`: a map of group extensions intertwines
  the conjugation actions on their abelian kernels along the induced map of quotient groups.

## References

See G. Karpilovsky, *Projective Representations of Finite Groups*, Marcel Dekker (1985), Ch. 1,
and I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Ch. 11.
-/

public section

namespace TauCeti.GroupExtension

open groupCohomology

universe u v w

variable {G : Type u} {M : Type v} {E : Type w} [Group G] [Group E]

section ConjAct

variable [CommGroup M] {S : GroupExtension M E G}

/-- Conjugating an abelian kernel by an element of the kernel does nothing. -/
theorem conjAct_inl (m : M) : S.conjAct (S.inl m) = 1 := by
  ext n
  refine S.inl_injective ?_
  rw [GroupExtension.inl_conjAct_comm, ← map_inv, ← map_mul, ← map_mul, mul_comm m n,
    mul_inv_cancel_right]
  simp

/-- Conjugation of an abelian kernel depends only on the image of the conjugating element in the
quotient. -/
theorem conjAct_eq_of_rightHom_eq {e e' : E} (h : S.rightHom e = S.rightHom e') :
    S.conjAct e = S.conjAct e' := by
  obtain ⟨m, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
  rw [map_mul, conjAct_inl, one_mul]

/-- **The action of `G` on an abelian kernel.** Conjugation in `E` descends along the projection
to `G` because it is trivial on the kernel, so any section presents it as a homomorphism
`G →* MulAut M`; `TauCeti.GroupExtension.conjActOfSection_eq` says the presentation does not depend
on the section. Mathlib's `GroupExtension.Splitting.conjAct` is the special case of a section that
is a homomorphism, which exists only for a split extension. -/
noncomputable def conjActOfSection (σ : S.Section) : G →* MulAut M where
  toFun g := S.conjAct (σ g)
  map_one' := by
    rw [conjAct_eq_of_rightHom_eq (e' := (1 : E)) (by simp), map_one]
  map_mul' g h := by
    rw [conjAct_eq_of_rightHom_eq (e' := σ g * σ h) (by simp), map_mul]

@[simp]
theorem conjActOfSection_apply (σ : S.Section) (g : G) : conjActOfSection σ g = S.conjAct (σ g) :=
  (rfl)

theorem conjActOfSection_eq (σ σ' : S.Section) :
    conjActOfSection σ = conjActOfSection (S := S) σ' := by
  ext g m
  exact DFunLike.congr_fun (conjAct_eq_of_rightHom_eq (S := S) (e := σ g) (e' := σ' g) (by simp)) m

/-- **An extension inducing the ambient action presents it through every section.** Given
`hact : S.InducesAction`, the conjugation action `TauCeti.GroupExtension.conjActOfSection σ`
presented by any section `σ` equals the ambient action `MulDistribMulAction.toMulAut G M`, as
homomorphisms `G →* MulAut M`. This is the forward implication of
`TauCeti.GroupExtension.inducesAction_iff_conjActOfSection_eq`, stated on the hypothesis so that it
can be applied as `hact.conjActOfSection_eq_toMulAut σ`. -/
theorem _root_.GroupExtension.InducesAction.conjActOfSection_eq_toMulAut [MulDistribMulAction G M]
    (hact : S.InducesAction) (σ : S.Section) :
    conjActOfSection σ = MulDistribMulAction.toMulAut G M := by
  ext g m
  simpa using GroupExtension.inducesAction_iff.1 hact (σ g) m

/-- **`InducesAction` says exactly that the descended conjugation action is the ambient one.** The
reverse implication is the constructor: it suffices to check the two actions agree after presenting
conjugation through a single section. -/
theorem inducesAction_iff_conjActOfSection_eq [MulDistribMulAction G M] (σ : S.Section) :
    S.InducesAction ↔ conjActOfSection σ = MulDistribMulAction.toMulAut G M := by
  refine ⟨fun hact => hact.conjActOfSection_eq_toMulAut σ,
    fun h => GroupExtension.inducesAction_iff.2 fun e m => ?_⟩
  rw [conjAct_eq_of_rightHom_eq (S := S) (e' := σ (S.rightHom e)) (by simp)]
  simpa using DFunLike.congr_fun (DFunLike.congr_fun h (S.rightHom e)) m

section

variable {X E Γ : Type*} [CommGroup X] [Group E] [Group Γ]
  (S : GroupExtension X E Γ)

/-- The quotient acts on the abelian kernel by conjugation by any lift. -/
@[instance_reducible]
noncomputable def _root_.GroupExtension.conjugationAction : MulDistribMulAction Γ X :=
  MulDistribMulAction.compHom X (TauCeti.GroupExtension.conjActOfSection S.surjInvRightHom)

/-- Conjugation by any lift of a quotient element computes its action on the kernel. -/
@[simp]
theorem _root_.GroupExtension.conjugationAction_rightHom_smul (e : E) (x : X) :
    letI := S.conjugationAction
    S.rightHom e • x = S.conjAct e x := by
  let := S.conjugationAction
  -- Evaluate the action through its defining homomorphism to kernel automorphisms.
  change TauCeti.GroupExtension.conjActOfSection S.surjInvRightHom (S.rightHom e) x = _
  rw [TauCeti.GroupExtension.conjActOfSection_apply,
    TauCeti.GroupExtension.conjAct_eq_of_rightHom_eq (S := S)
      (S.surjInvRightHom.rightHom_section (S.rightHom e))]

/-- The quotient action is induced by the group extension. -/
theorem _root_.GroupExtension.inducesAction_conjugationAction :
    letI := S.conjugationAction
    S.InducesAction :=
  letI := S.conjugationAction
  GroupExtension.inducesAction_iff.2 fun e x ↦ (S.conjugationAction_rightHom_smul e x).symm

/-- A map of extensions intertwines their quotient actions on abelian kernels, including when
the quotient group changes. -/
theorem _root_.GroupExtension.map_conjugationAction_smul {Y F Δ : Type*}
    [CommGroup Y] [Group F] [Group Δ]
    (T : GroupExtension Y F Δ) (f : X →* Y) (g : E →* F) (φ : Γ →* Δ)
    (hi : T.inl.comp f = g.comp S.inl) (hq : T.rightHom.comp g = φ.comp S.rightHom)
    (γ : Γ) (x : X) :
    letI := S.conjugationAction
    letI := T.conjugationAction
    f (γ • x) = φ γ • f x := by
  let := S.conjugationAction
  let := T.conjugationAction
  obtain ⟨e, rfl⟩ := S.rightHom_surjective γ
  have hq' : T.rightHom (g e) = φ (S.rightHom e) := DFunLike.congr_fun hq e
  have hi' (y : X) : T.inl (f y) = g (S.inl y) := DFunLike.congr_fun hi y
  rw [← hq', S.conjugationAction_rightHom_smul, T.conjugationAction_rightHom_smul]
  apply T.inl_injective
  rw [hi', T.inl_conjAct_comm, hi', S.inl_conjAct_comm, map_mul, map_mul, map_inv]

end

end ConjAct

section FactorSetFun

variable [Group M] {S : GroupExtension M E G}

/-- **The factor set of a section**, as a bare function: `σ g * σ h * (σ (g * h))⁻¹` lies in the
kernel, and this is its preimage there. For arbitrary kernels it satisfies the noncommutative
cocycle law `GroupExtension.Section.factorSetFun_mul`. When the kernel is abelian, the section
is normalized and the ambient action is the conjugation action, it bundles as a `FactorSet`; see
`TauCeti.GroupExtension.factorSet`. -/
noncomputable def factorSetFun (σ : S.Section) (p : G × G) : M :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹,
      GroupExtension.Section.mul_mul_mul_inv_mem_range_inl σ p.1 p.2⟩

@[simp]
theorem inl_factorSetFun (σ : S.Section) (g h : G) :
    S.inl (factorSetFun σ (g, h)) = σ g * σ h * (σ (g * h))⁻¹ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

/-- The kernel inclusion sends the factor of a section at the pair of identities to the value of
the section at the identity. -/
theorem inl_factorSetFun_one_one (σ : S.Section) : S.inl (factorSetFun σ (1, 1)) = σ 1 := by
  simp

/-- **The factor set measures the failure of a section to be a homomorphism.** This matches the
convention of `TauCeti.FactorSet.canonicalSection_mul`. -/
theorem section_mul (σ : S.Section) (g h : G) :
    (σ g : E) * σ h = S.inl (factorSetFun σ (g, h)) * σ (g * h) := by
  rw [inl_factorSetFun, inv_mul_cancel_right]

/-- **A map of extensions that carries one section to another carries their factor sets to each
other.** Let `φ : E →* E'` map a section `σ` of `S` to a section `σ'` of `S'` over a homomorphism
`β` of the quotients: `φ (σ g) = σ' (β g)`. Then `φ` sends the factor `f(g, h)` of `σ` to the
factor `f'(β g, β h)` of `σ'`. Neither section need be normalized, and no abelian-kernel
hypothesis is required. -/
theorem _root_.GroupExtension.Section.map_inl_factorSetFun {M' E' G' : Type*} [Group M']
    [Group E'] [Group G'] {S' : GroupExtension M' E' G'} (σ : S.Section) (σ' : S'.Section)
    (φ : E →* E') (β : G →* G') (hσ : ∀ g, φ (σ g) = σ' (β g)) (g h : G) :
    φ (S.inl (factorSetFun σ (g, h))) = S'.inl (factorSetFun σ' (β g, β h)) := by
  simp only [inl_factorSetFun, map_mul, map_inv, hσ]

/-- **Multiplication in the coordinates of a section.** Writing the elements of an extension as
`S.inl m * σ g`, the product of two of them has kernel coordinate twisted by conjugation by the
section and by its factor set. No abelian-kernel hypothesis is required. -/
theorem _root_.GroupExtension.Section.inl_mul_section_mul_inl_mul_section (σ : S.Section)
    (m n : M) (g h : G) :
    S.inl m * σ g * (S.inl n * σ h) =
      S.inl (m * S.conjAct (σ g) n * factorSetFun σ (g, h)) * σ (g * h) := by
  simp only [map_mul, GroupExtension.inl_conjAct_comm, inl_factorSetFun]
  group

/-- A normalized section has trivial factor whenever its first argument is the identity. -/
@[simp]
theorem _root_.GroupExtension.Section.factorSetFun_one_left (σ : S.Section)
    (hσ : σ 1 = 1) (g : G) :
    factorSetFun σ (1, g) = 1 := by
  apply S.inl_injective
  simp [hσ]

/-- A normalized section has trivial factor whenever its second argument is the identity. -/
@[simp]
theorem _root_.GroupExtension.Section.factorSetFun_one_right (σ : S.Section)
    (hσ : σ 1 = 1) (g : G) :
    factorSetFun σ (g, 1) = 1 := by
  apply S.inl_injective
  simp [hσ]

/-- Section factors satisfy the noncommutative cocycle law, with conjugation by the section.
No abelian-kernel hypothesis is required. -/
theorem _root_.GroupExtension.Section.factorSetFun_mul (σ : S.Section) (g h j : G) :
    factorSetFun σ (g, h) * factorSetFun σ (g * h, j) =
      S.conjAct (σ g) (factorSetFun σ (h, j)) * factorSetFun σ (g, h * j) := by
  apply S.inl_injective
  simp only [map_mul, GroupExtension.inl_conjAct_comm, inl_factorSetFun]
  simp [mul_assoc]

/-- **Conjugation by a section is multiplicative up to an inner automorphism**, namely conjugation
by the section factor. No abelian-kernel hypothesis is required. -/
theorem _root_.GroupExtension.Section.conjAct_mul_conjAct (σ : S.Section) (g h : G) :
    S.conjAct (σ g) * S.conjAct (σ h) =
      MulAut.conj (factorSetFun σ (g, h)) * S.conjAct (σ (g * h)) := by
  ext m
  apply S.inl_injective
  simp only [MulAut.mul_apply, GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_inv,
    inl_factorSetFun]
  group

/-- For a central extension the section factors satisfy the cocycle law of the trivial action:
`α(g, h) α(gh, j) = α(h, j) α(g, hj)`. -/
theorem _root_.GroupExtension.Section.factorSetFun_mul_of_le_center (σ : S.Section)
    (hS : S.inl.range ≤ Subgroup.center E) (g h j : G) :
    factorSetFun σ (g, h) * factorSetFun σ (g * h, j) =
      factorSetFun σ (h, j) * factorSetFun σ (g, h * j) := by
  rw [σ.factorSetFun_mul, GroupExtension.conjAct_eq_one_of_le_center hS, MulAut.one_apply]

end FactorSetFun

section FactorSet

variable [CommGroup M] {S : GroupExtension M E G} [MulDistribMulAction G M]

theorem isMulCocycle₂_factorSetFun (σ : S.Section) (hact : S.InducesAction) :
    IsMulCocycle₂ (factorSetFun σ) := by
  intro g₁ g₂ g₃
  rw [mul_comm (factorSetFun σ (g₁ * g₂, g₃)), GroupExtension.Section.factorSetFun_mul,
    GroupExtension.inducesAction_iff.1 hact, GroupExtension.Section.rightHom_section]

/-- **The factor set of a normalized section** of an extension whose conjugation action on its
abelian kernel is the ambient one. -/
noncomputable def factorSet (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    FactorSet G M where
  toFun := factorSetFun σ
  isMulCocycle₂' := isMulCocycle₂_factorSetFun σ hact
  map_one_one' := σ.factorSetFun_one_left hσ 1

@[simp]
theorem coe_factorSet (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) :
    ⇑(factorSet σ hσ hact) = factorSetFun σ :=
  FactorSet.coe_mk _ _ _

theorem inl_factorSet (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction) (g h : G) :
    S.inl (factorSet σ hσ hact (g, h)) = σ g * σ h * (σ (g * h))⁻¹ := by
  simp only [coe_factorSet]
  exact inl_factorSetFun σ g h

/-- **The factor set of a section transported along a homomorphism of extensions** `φ` over the
identity of `G` that restricts to the equivariant `f` on the kernels is the pushforward along `f`
of the factor set of the section. -/
theorem factorSet_monoidHomComp {N : Type*} [CommGroup N] [MulDistribMulAction G N]
    {E' : Type*} [Group E'] {S' : GroupExtension N E' G} (σ : S.Section) (hσ : σ 1 = 1)
    (hact : S.InducesAction) (hact' : S'.InducesAction) (f : M →*[G] N) (φ : E →* E')
    (hinl : φ.comp S.inl = S'.inl.comp f.toMonoidHom) (hright : S'.rightHom.comp φ = S.rightHom) :
    factorSet (σ.monoidHomComp φ hright) (by rw [σ.monoidHomComp_apply, hσ, map_one]) hact' =
      (factorSet σ hσ hact).map f := by
  -- The two factor sets agree after the injective inclusion of the kernel into `E'`, since `φ`
  -- carries `σ` to the transported section.
  ext ⟨g, h⟩
  refine S'.inl_injective ?_
  have key : S'.inl (f (factorSet σ hσ hact (g, h))) = φ (S.inl (factorSet σ hσ hact (g, h))) :=
    (DFunLike.congr_fun hinl _).symm
  rw [FactorSet.map_apply, key, coe_factorSet, coe_factorSet,
    σ.map_inl_factorSetFun (σ.monoidHomComp φ hright) φ (MonoidHom.id G)
      (fun g ↦ (σ.monoidHomComp_apply φ hright g).symm), MonoidHom.id_apply, MonoidHom.id_apply]

end FactorSet

section Equiv

variable [CommGroup M] {S : GroupExtension M E G} [MulDistribMulAction G M]
  (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)

/-- The comparison homomorphism `⟨a, g⟩ ↦ inl a * σ g` from the twisted product built from the
factor set of `σ` back to the extension. It is an isomorphism; see
`TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`. -/
noncomputable def ofFactorSetHom : (factorSet σ hσ hact).Extension →* E where
  toFun x := S.inl x.left * σ x.right
  map_one' := by simp [hσ]
  map_mul' x y := by
    simp only [FactorSet.Extension.mul_left, FactorSet.Extension.mul_right, map_mul,
      σ.inl_smul hact, coe_factorSet, inl_factorSetFun]
    group

@[simp]
theorem ofFactorSetHom_apply (x : (factorSet σ hσ hact).Extension) :
    ofFactorSetHom σ hσ hact x = S.inl x.left * σ x.right :=
  (rfl)

/-- **An extension with abelian kernel is the twisted product built from its factor set.** -/
noncomputable def factorSetToGroupExtensionEquiv : (factorSet σ hσ hact).groupExtension.Equiv S :=
  GroupExtension.Equiv.ofMonoidHom (ofFactorSetHom σ hσ hact)
    (by ext a; simp [hσ])
    (by ext x; simp)

@[simp]
theorem factorSetToGroupExtensionEquiv_apply (x : (factorSet σ hσ hact).Extension) :
    factorSetToGroupExtensionEquiv σ hσ hact x = S.inl x.left * σ x.right :=
  (rfl)

/-- The `G`-coordinate of the twisted-product form of `x : E` is its image in `G`. -/
@[simp]
theorem factorSetToGroupExtensionEquiv_symm_apply_right (x : E) :
    ((factorSetToGroupExtensionEquiv σ hσ hact).symm x).right = S.rightHom x := by
  simpa using
    GroupExtension.Equiv.rightHom_map (factorSetToGroupExtensionEquiv σ hσ hact).symm x

/-- The twisted-product form of `inl a * σ g` is `⟨a, g⟩`. -/
@[simp]
theorem factorSetToGroupExtensionEquiv_symm_inl_mul (a : M) (g : G) :
    (factorSetToGroupExtensionEquiv σ hσ hact).symm (S.inl a * σ g) = ⟨a, g⟩ := by
  rw [← factorSetToGroupExtensionEquiv_apply σ hσ hact ⟨a, g⟩,
    GroupExtension.Equiv.symm_apply_apply]

/-- Every `x : E` is `inl a * σ (rightHom x)`, with `a` the `M`-coordinate of its twisted-product
form. -/
theorem inl_factorSetToGroupExtensionEquiv_symm_left_mul (x : E) :
    S.inl ((factorSetToGroupExtensionEquiv σ hσ hact).symm x).left * σ (S.rightHom x) = x := by
  rw [← factorSetToGroupExtensionEquiv_symm_apply_right σ hσ hact x,
    ← factorSetToGroupExtensionEquiv_apply, GroupExtension.Equiv.apply_symm_apply]

section Map

variable {N : Type*} [CommGroup N] [MulDistribMulAction G N] (f : M →*[G] N)

/-- **The homomorphism from an extension to the twisted product of the pushforward of its factor
set** along an equivariant `f : M → N`: identify `E` with the twisted product of the factor set of
`σ`, by the inverse of `TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`, and apply `f` to
the `M`-coordinate (`TauCeti.FactorSet.mapExtension`). It restricts to `f` on the kernels
(`TauCeti.GroupExtension.toFactorSetMapHom_comp_inl`) and covers the identity of `G`
(`TauCeti.GroupExtension.rightHom_comp_toFactorSetMapHom`). -/
noncomputable def toFactorSetMapHom : E →* ((factorSet σ hσ hact).map f).Extension :=
  ((factorSet σ hσ hact).mapExtension f).comp
    (factorSetToGroupExtensionEquiv σ hσ hact).symm.toMulEquiv.toMonoidHom

/-- `TauCeti.GroupExtension.toFactorSetMapHom` is `TauCeti.FactorSet.mapExtension` after the inverse
of `TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`. -/
theorem coe_toFactorSetMapHom :
    ⇑(toFactorSetMapHom σ hσ hact f) =
      (factorSet σ hσ hact).mapExtension f ∘ (factorSetToGroupExtensionEquiv σ hσ hact).symm :=
  (rfl)

@[simp]
theorem toFactorSetMapHom_comp_inl :
    (toFactorSetMapHom σ hσ hact f).comp S.inl =
      (FactorSet.inl ((factorSet σ hσ hact).map f)).comp f.toMonoidHom := by
  refine MonoidHom.ext fun m => ?_
  rw [MonoidHom.comp_apply, coe_toFactorSetMapHom, Function.comp_apply,
    GroupExtension.Equiv.map_inl, FactorSet.groupExtension_inl]
  exact DFunLike.congr_fun (FactorSet.mapExtension_comp_inl _ f) m

@[simp]
theorem rightHom_comp_toFactorSetMapHom :
    (FactorSet.rightHom ((factorSet σ hσ hact).map f)).comp (toFactorSetMapHom σ hσ hact f) =
      S.rightHom := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, coe_toFactorSetMapHom, Function.comp_apply,
    ← factorSetToGroupExtensionEquiv_symm_apply_right σ hσ hact x]
  exact (DFunLike.congr_fun (FactorSet.rightHom_comp_mapExtension _ f) _).trans
    (FactorSet.rightHom_apply _ _)

end Map

section Comap

variable {G' : Type*} [Group G'] [MulDistribMulAction G' M] (φ : G' →* G)
  (hφ : ∀ (g : G') (m : M), g • m = φ g • m)

/-- **The homomorphism from the twisted product of the pullback of the factor set of `σ`** along
`φ : G' → G` to the extension: the homomorphism of twisted products
`TauCeti.FactorSet.comapExtension` over `φ`, followed by the identification
`TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`. It is the identity on the kernels
(`TauCeti.GroupExtension.ofFactorSetComapHom_comp_inl`) and covers `φ`
(`TauCeti.GroupExtension.rightHom_comp_ofFactorSetComapHom`). -/
noncomputable def ofFactorSetComapHom : ((factorSet σ hσ hact).comap φ hφ).Extension →* E :=
  (factorSetToGroupExtensionEquiv σ hσ hact).toMulEquiv.toMonoidHom.comp
    ((factorSet σ hσ hact).comapExtension φ hφ)

/-- `TauCeti.GroupExtension.ofFactorSetComapHom` is `TauCeti.FactorSet.comapExtension` followed by
`TauCeti.GroupExtension.factorSetToGroupExtensionEquiv`. -/
theorem coe_ofFactorSetComapHom :
    ⇑(ofFactorSetComapHom σ hσ hact φ hφ) =
      factorSetToGroupExtensionEquiv σ hσ hact ∘ (factorSet σ hσ hact).comapExtension φ hφ :=
  (rfl)

@[simp]
theorem ofFactorSetComapHom_comp_inl :
    (ofFactorSetComapHom σ hσ hact φ hφ).comp (FactorSet.inl ((factorSet σ hσ hact).comap φ hφ)) =
      S.inl := by
  refine MonoidHom.ext fun m => ?_
  rw [MonoidHom.comp_apply, coe_ofFactorSetComapHom, Function.comp_apply,
    ← MonoidHom.comp_apply ((factorSet σ hσ hact).comapExtension φ hφ),
    FactorSet.comapExtension_comp_inl, ← FactorSet.groupExtension_inl]
  exact GroupExtension.Equiv.map_inl _ m

@[simp]
theorem rightHom_comp_ofFactorSetComapHom :
    S.rightHom.comp (ofFactorSetComapHom σ hσ hact φ hφ) =
      φ.comp (FactorSet.rightHom ((factorSet σ hσ hact).comap φ hφ)) := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, coe_ofFactorSetComapHom, Function.comp_apply,
    GroupExtension.Equiv.rightHom_map, FactorSet.groupExtension_rightHom]
  exact DFunLike.congr_fun (FactorSet.rightHom_comp_comapExtension _ φ hφ) x

end Comap

end Equiv

section Normalize

variable [Group M] {S : GroupExtension M E G}

open scoped Classical in
/-- Any section can be corrected at the identity to a normalized one; see
`TauCeti.GroupExtension.normalizeSection_one` and
`TauCeti.GroupExtension.normalizeSection_apply`. -/
noncomputable def normalizeSection (σ : S.Section) : S.Section where
  toFun g := if g = 1 then 1 else σ g
  rightInverse_rightHom g := by by_cases hg : g = 1 <;> simp [hg]

@[simp]
theorem normalizeSection_one (σ : S.Section) : normalizeSection σ 1 = 1 := by
  simp [normalizeSection]

@[simp]
theorem normalizeSection_apply (σ : S.Section) (g : G) [Decidable (g = 1)] :
    normalizeSection σ g = if g = 1 then 1 else σ g := by
  by_cases hg : g = 1 <;> simp [normalizeSection, hg]

@[simp]
theorem normalizeSection_apply_of_ne (σ : S.Section) {g : G} (hg : g ≠ 1) :
    normalizeSection σ g = σ g := by
  simp [normalizeSection, hg]

end Normalize

section Exists

variable [CommGroup M] {S : GroupExtension M E G} [MulDistribMulAction G M]

/-- **Every group extension with abelian kernel arises from a factor set**, provided the ambient
action of `G` on the kernel is the one the extension conjugates by. -/
theorem exists_factorSet (hact : S.InducesAction) :
    ∃ α : FactorSet G M, Nonempty (α.groupExtension.Equiv S) :=
  ⟨_, ⟨factorSetToGroupExtensionEquiv (normalizeSection S.surjInvRightHom)
    (normalizeSection_one _) hact⟩⟩

end Exists

section RoundTrip

variable [CommGroup M] [MulDistribMulAction G M] (α : FactorSet G M)

/-- **Reading the factor set back off the extension it builds returns it unchanged**, when the
factor set is read off the canonical section. -/
theorem factorSet_canonicalSection :
    factorSet α.canonicalSection α.canonicalSection_one α.inducesAction_groupExtension = α := by
  ext p
  obtain ⟨g, h⟩ := p
  refine FactorSet.inl_injective α ?_
  rw [← FactorSet.groupExtension_inl,
    inl_factorSet α.canonicalSection α.canonicalSection_one α.inducesAction_groupExtension g h,
    FactorSet.groupExtension_inl, FactorSet.canonicalSection_mul, mul_inv_cancel_right]

end RoundTrip

section SectionDiff

variable [Group M] {S : GroupExtension M E G} (σ σ' : S.Section)

/-- The difference of two sections, as a function `G → M`: `σ g * (σ' g)⁻¹` lies in the kernel, and
this is its preimage there. It is the rescaling relating the two factor sets; see
`TauCeti.GroupExtension.isMulCoboundary₂_div`. -/
noncomputable def sectionDiff (g : G) : M :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨σ g * (σ' g)⁻¹, GroupExtension.Section.mul_inv_mem_range_inl σ σ' g⟩

@[simp]
theorem inl_sectionDiff (g : G) : S.inl (sectionDiff σ σ' g) = σ g * (σ' g)⁻¹ :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

open SemidirectProduct in
/-- The difference with the canonical splitting reads off the first coordinate. -/
@[simp] theorem _root_.GroupExtension.Splitting.sectionDiff_inr_splitting_apply
    {Γ H : Type*} [Group Γ] [Group H] {μ : Γ →* MulAut H}
    (t : (toGroupExtension μ).Splitting) (g : Γ) :
    sectionDiff t.toSection (inr_splitting μ).toSection g = (t g).left := by
  have h := inl_sectionDiff t.toSection (inr_splitting μ).toSection g
  rw [toGroupExtension_inl] at h
  simpa only [left_inl, mul_left, GroupExtension.Splitting.toSection_apply, inr_splitting_apply,
    ← map_inv, left_inr, map_one, mul_one] using congrArg SemidirectProduct.left h

end SectionDiff

section Coboundary

variable [CommGroup M] {S : GroupExtension M E G} (σ σ' : S.Section) [MulDistribMulAction G M]
  (hσ : σ 1 = 1) (hσ' : σ' 1 = 1) (hact : S.InducesAction)

omit hσ hσ' in
/-- **The factor-set functions of two sections differ by the coboundary of their difference**,
with the coboundary spelled as in `groupCohomology.IsMulCoboundary₂`. This is the identity behind
the section-independence of extension classes. The sections need not send `1` to `1`, so this
also compares cocycles obtained from arbitrary choices of quotient representatives. -/
theorem _root_.GroupExtension.Section.factorSetFun_div_factorSetFun
    (hact : S.InducesAction) (g h : G) :
    factorSetFun σ (g, h) / factorSetFun σ' (g, h) =
      g • sectionDiff σ σ' h / sectionDiff σ σ' (g * h) * sectionDiff σ σ' g := by
  have e₁ : (σ g : E) * σ h
      = S.inl (factorSetFun σ (g, h) * sectionDiff σ σ' (g * h)) * σ' (g * h) := by
    rw [map_mul, inl_factorSetFun, inl_sectionDiff]
    group
  have e₂ : (σ g : E) * σ h
      = S.inl (g • sectionDiff σ σ' h * sectionDiff σ σ' g * factorSetFun σ' (g, h))
        * σ' (g * h) := by
    rw [map_mul, map_mul, σ.inl_smul hact, inl_sectionDiff, inl_sectionDiff, inl_factorSetFun]
    group
  have key := S.inl_injective (mul_right_cancel (e₁.symm.trans e₂))
  rw [eq_comm, div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, ← key]

/-- **Two normalized sections give cohomologous factor sets.** Combined with
`TauCeti.FactorSet.nonempty_groupExtensionEquiv`, which turns a coboundary back into an equivalence
of extensions, this says the class of the factor set in `H²(G, M)` is an invariant of the
extension. -/
theorem isMulCoboundary₂_div :
    IsMulCoboundary₂ fun p : G × G => factorSet σ hσ hact p / factorSet σ' hσ' hact p :=
  ⟨sectionDiff σ σ', fun g h => by
    simpa only [coe_factorSet] using (σ.factorSetFun_div_factorSetFun σ' hact g h).symm⟩

end Coboundary

section CentralCoboundary

variable [Group M] {S : GroupExtension M E G} (σ σ' : S.Section)

/-- **For a central extension, the factor-set functions of two sections differ by the coboundary
of their difference for the trivial action.** The kernel of a central extension is commutative, so
no commutativity instance is assumed. -/
theorem _root_.GroupExtension.Section.factorSetFun_div_factorSetFun_of_le_center
    (hS : S.inl.range ≤ Subgroup.center E) (g h : G) :
    factorSetFun σ (g, h) / factorSetFun σ' (g, h) =
      sectionDiff σ σ' h / sectionDiff σ σ' (g * h) * sectionDiff σ σ' g := by
  let : CommGroup M :=
    { ‹Group M› with
      mul_comm a b := S.inl_injective <| by
        rw [map_mul, map_mul]
        exact Subgroup.mem_center_iff.mp (hS ⟨b, rfl⟩) (S.inl a) }
  let := TauCeti.trivialMulDistribMulAction G M
  simpa only [TauCeti.trivialMulDistribMulAction_smul] using
    σ.factorSetFun_div_factorSetFun σ'
      ((GroupExtension.inducesAction_iff_smul_eq_self hS).2
        TauCeti.trivialMulDistribMulAction_smul) g h

end CentralCoboundary

section MapCentral

variable [Group M] {S : GroupExtension M E G} {M' E' G' : Type*} [Group M'] [Group E'] [Group G']
  {S' : GroupExtension M' E' G'}

/-- **Pushing a section along a map of extensions into a central extension changes its factor set
by a coboundary.** Let `φ : E →* E'` induce `β : G →* G'` on the quotients, and write
`φ (σ g) = d(g) σ'(β g)` with `d(g) ∈ M'` for sections `σ` of `S` and `σ'` of `S'`. If `S'` is
central, then `φ` sends the factor `f(g, h)` of `σ` to `d(g) d(h) f'(β g, β h) d(gh)⁻¹`, where `f'`
is the factor set of `σ'`. -/
theorem _root_.GroupExtension.Section.map_inl_factorSetFun_of_le_center (σ : S.Section)
    (σ' : S'.Section) (hS' : S'.inl.range ≤ Subgroup.center E') (φ : E →* E') (β : G →* G')
    (d : G → M') (hσ : ∀ g, φ (σ g) = S'.inl (d g) * σ' (β g)) (g h : G) :
    φ (S.inl (factorSetFun σ (g, h))) =
      S'.inl (d g * d h * factorSetFun σ' (β g, β h) / d (g * h)) := by
  have hc : Commute (σ' (β g)) (S'.inl (d h)) :=
    Subgroup.mem_center_iff.mp (hS' ⟨d h, rfl⟩) (σ' (β g))
  simp only [inl_factorSetFun, map_mul, map_inv, hσ, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    hc.left_comm]

end MapCentral

section EvalFactorSet

variable [CommGroup M] (S : GroupExtension M E G) (k : Type*) [Semiring k] [Module k (Additive M)]

/-- The factor set of a section `σ`, extended linearly to `2`-chains with coefficients in `k`:
`∑ nᵢ [gᵢ | hᵢ] ↦ ∑ nᵢ f(gᵢ, hᵢ)`, where `f(g, h) ∈ M` is the preimage of `σ g σ h σ(gh)⁻¹`
(`TauCeti.GroupExtension.factorSetFun`) and values are written additively. -/
noncomputable def _root_.GroupExtension.evalFactorSet (σ : S.Section) :
    (G × G →₀ k) →ₗ[k] Additive M :=
  Finsupp.linearCombination k fun p ↦ Additive.ofMul (factorSetFun σ p)

theorem _root_.GroupExtension.evalFactorSet_eq_linearCombination (σ : S.Section) :
    S.evalFactorSet k σ = Finsupp.linearCombination k fun p ↦ Additive.ofMul (factorSetFun σ p) :=
  (rfl)

variable {k} in
@[simp]
theorem _root_.GroupExtension.evalFactorSet_single (σ : S.Section) (g h : G) (n : k) :
    S.evalFactorSet k σ (Finsupp.single (g, h) n) = n • Additive.ofMul (factorSetFun σ (g, h)) := by
  simp [GroupExtension.evalFactorSet_eq_linearCombination]

end EvalFactorSet

end TauCeti.GroupExtension

namespace GroupExtension

open TauCeti.GroupExtension

section SectionComap

variable {M E Q G G' : Type*} [Group M] [Group E] [Group Q] [Group G] [Group G']
  (S : GroupExtension M E Q) (q : G →* Q) (f : G' →* G)

/-- The factor set of `GroupExtension.pullbackSectionComap` is the factor set of the original
section, read along `f`. -/
@[simp]
theorem factorSetFun_pullbackSectionComap (σ : (S.pullback q).Section) (p : G' × G') :
    factorSetFun (S.pullbackSectionComap q f σ) p = factorSetFun σ (f p.1, f p.2) := by
  obtain ⟨a, b⟩ := p
  have h₁ := congrArg (S.pullbackSnd (q.comp f))
    (inl_factorSetFun (S.pullbackSectionComap q f σ) a b)
  have h₂ := congrArg (S.pullbackSnd q) (inl_factorSetFun σ (f a) (f b))
  rw [← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [map_mul, map_inv, pullbackSnd_apply, coe_pullbackSectionComap_apply]

end SectionComap

end GroupExtension
