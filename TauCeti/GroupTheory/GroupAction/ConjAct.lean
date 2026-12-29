/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Subgroup.Actions
import TauCeti.Data.ZMod.MonoidHomEquiv
import Mathlib.Tactic.Group

/-!
# Conjugation of homomorphisms and subgroups

A normal subgroup `N` of `G` carries the conjugation action `MulAut.conjNormal` of the whole of
`G`. Its kernel is the centralizer of `N`, and it carries `N` itself onto the inner automorphisms
of `N`. Conjugation by an element of `N` itself is inner, so a homomorphism `ψ : N →* M` to a
*commutative* monoid cannot see it: conjugate elements of `N` have the same image in `M`.

Dually, conjugation by `c` cannot move an element commuting with `c`, so such an element lies
in `c H c⁻¹` exactly when it lies in `H`; a *central* element of `H` lies in every conjugate.

A conjugate `gΓg⁻¹` sees `g` only modulo the normalizer of `Γ` on the right, and multiplying `g`
on the left by an element of the normalizer of `Γ₁` conjugates the relative stabilizer
`(gΓ₂g⁻¹).subgroupOf Γ₁` by that element. `TauCeti.NumberTheory.HeckeRing.StabConjugation` turns
these into equivalences of Hecke decomposition quotients.

For an action of `G` on a type, translation by `g` carries the orbits of a subgroup `H` onto the
orbits of its conjugate `g H g⁻¹`. If the action is faithful, a point stabilizer acts faithfully
by conjugation on every transitive normal subgroup. The stabilizer of `g • a` in a normal
subgroup is the conjugate by `g` of the stabilizer of `a`.

Monoid homomorphisms into a group carry the conjugation action in their codomain.
Precomposition induces pullback on the quotient by this action, with identity and composition
laws. Postcomposition by a target homomorphism is likewise functorial on the quotient, and a
source isomorphism transports classes by pullback along its inverse. Source automorphisms act on
that quotient by pullback along their inverses. A homomorphism from the cyclic group `ℤ/Nℤ` is
determined by its value at the generator, so its class is the conjugacy class of that value.

Source automorphisms already act on monoid homomorphisms themselves, by the based action
`φ • ρ = ρ ∘ φ⁻¹`. It commutes with conjugation in the codomain, so the quotient map to conjugacy
classes is equivariant. An inner automorphism `MulAut.conj g` acts on homomorphisms into a group
by conjugation by `(ρ g)⁻¹` in the target, and fixes `ρ` exactly when `ρ g` commutes with every
value of `ρ`.

## Main statements

* `MonoidHom.instMulActionMulAut`: the based action `φ • ρ = ρ ∘ φ⁻¹` of `MulAut G` on `G →* K`.
* `MonoidHom.conj_smul`: an inner automorphism acts by conjugation in the target.
* `MonoidHom.conj_smul_eq_self_iff`: `MulAut.conj g` fixes `ρ` iff `ρ g` commutes with the image.
* `MonoidHom.forall_conj_smul_eq_self_iff`: all inner automorphisms fix `ρ` iff the values of `ρ`
  commute pairwise.
* `MonoidHom.ConjugacyClass`: monoid homomorphisms modulo simultaneous conjugation.
* `MonoidHom.conjugacyClass_eq_iff_isConj_mzmod`: two homomorphisms from `ℤ/Nℤ` are conjugate
  exactly when their values at the generator are.
* `MonoidHom.ConjugacyClass.pullback_id` and `MonoidHom.ConjugacyClass.pullback_comp`:
  identity and composition of pullbacks.
* `MonoidHom.ConjugacyClass.postcomp`: the map of conjugacy classes induced by a target
  homomorphism, with identity and composition laws.
* `MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff` and
  `MonoidHom.ConjugacyClass.postcomp_subtype_injective_iff`: the image and the injectivity of the
  map of conjugacy classes induced by the inclusion of a subgroup.
* `MonoidHom.ConjugacyClass.congr`: transport of conjugacy classes along a source isomorphism.
* `ConjAct.toConjAct_smul_eq_self_iff`: conjugation by `u` fixes `a` iff `u` and `a` commute.
* `ConjAct.units_smul_eq_self_iff`: conjugation by a unit `u` of a monoid fixes `a` iff `u` and
  `a` commute.
* `ConjAct.mk_eq_mk_iff_isConj`: conjugation orbits are the classes of `IsConj`.
* `MulAut.isConj_conjNormal_of_inv_mul_mem`: conjugating an element of a normal subgroup `N` by
  `g` and by `g₀` gives conjugate elements of `N` when `g₀⁻¹ g ∈ N`.
* `MonoidHom.map_conjNormal_val`: a homomorphism from a normal subgroup to a commutative monoid is
  unchanged by conjugation by an element of that subgroup.
* `MonoidHom.map_conjNormal_eq_of_inv_mul_mem`: composed with conjugation by `g`, such a
  homomorphism depends only on the coset `g N`.
* `MulAut.ker_conjNormal`: the kernel of conjugation on a normal subgroup is its centralizer.
* `MulAut.map_conjNormal_self_eq_range_conj`: conjugation carries a normal subgroup onto its
  inner automorphisms.
* `MulAut.conjNormal_pow_conjNormal_pow`: if `x ^ l ∈ N`, conjugating by `x ^ i` and then by
  `x ^ j` (`i j : Fin l`) agrees with conjugating by `x ^ (i + j)`, up to an inner automorphism of
  `N` by a power of `x ^ l`.
* `MulAut.conjNormal_conjNormal_of_mul_self_eq_one`: conjugation by `c` with `c * c = 1` is an
  involution of every normal subgroup.
* `Subgroup.conjugationAction`: the explicit conjugation action on a normal subgroup.
* `Subgroup.inv_mul_mul_mem_conjAct_smul_iff`: conjugation preserves subgroup membership.
* `Subgroup.mem_conjAct_smul_iff`: membership in a conjugate `g H g⁻¹`.
* `Subgroup.eq_conjAct_smul_iff`: `K = g H g⁻¹` exactly when `g x g⁻¹ ∈ K ↔ x ∈ H` for all `x`.
* `Subgroup.map_conjAct_smul`: conjugate subgroups have the same image under a homomorphism to a
  commutative group.
* `Subgroup.conjAct_smul_zpowers`: the conjugate of the cyclic subgroup generated by `x` is
  generated by the conjugate of `x`.
* `Subgroup.mem_conjAct_smul_iff_of_commute`: an element commuting with `c` lies in `c H c⁻¹`
  exactly when it lies in `H`; in particular a central element of `H` lies in each conjugate.
* `Subgroup.inclusion_conj_smul`: the inclusion of a normal subgroup into a larger normal
  subgroup commutes with conjugation.
* `Subgroup.conjAct_smul_mul_right_of_mem_normalizer`: `(gh)Γ(gh)⁻¹ = gΓg⁻¹` when `h`
  normalizes `Γ`.
* `Subgroup.subgroupOf_conjAct_smul_mul_left_of_mem_normalizer`: left multiplication of `g` by an
  element of the normalizer of `Γ₁` conjugates `(gΓ₂g⁻¹).subgroupOf Γ₁`.
* `TauCeti.MulAction.orbitRel_smul_smul_iff_of_conjAct_smul_eq`: `g • x` and `g • y` lie in the
  same orbit of `g H g⁻¹` exactly when `x` and `y` lie in the same orbit of `H`.
* `TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq`: the orbit of `g • x` under `g H g⁻¹` is the
  translate by `g` of the orbit of `x` under `H`.
* `TauCeti.MulAction.stabilizer_smul_eq_conjNormal_smul`: for a normal subgroup `N`, the
  stabilizer of `g • a` in `N` is the conjugate by `g` of the stabilizer of `a` in `N`.
* `Subgroup.stabilizer_conjNormal_injective`: in a faithful action, the conjugation map
  from a point stabilizer to `MulAut N` is injective for every transitive normal subgroup `N`.
* `TauCeti.ConjPoint`: the type `G` with the action of `G` itself by conjugation, and
  `TauCeti.ConjPoint.toPoint` identifies `G` with it.
* `TauCeti.ConjPoint.stabilizer_toPoint`: the stabilizer of a point is the centralizer of the
  element.
* `TauCeti.ConjPoint.orbitRel_toPoint_iff`: two points lie in one orbit exactly when the elements
  are conjugate.
* `MonoidHom.conjPointMap`: a homomorphism as an equivariant map for the actions by conjugation.
-/

public section

/-- An element `u` fixes `a` under conjugation if and only if `u` and `a` commute. -/
theorem ConjAct.toConjAct_smul_eq_self_iff {G : Type*} [Group G] (u a : G) :
    ConjAct.toConjAct u • a = a ↔ Commute u a := by
  rw [ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- A unit `u` of a monoid `M` fixes `a : M` under conjugation if and only if `u` and `a`
commute in `M`. -/
theorem ConjAct.units_smul_eq_self_iff {M : Type*} [Monoid M] (u : ConjAct Mˣ) (a : M) :
    u • a = a ↔ Commute ((ConjAct.ofConjAct u : Mˣ) : M) a := by
  rw [ConjAct.units_smul_def, Units.mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- Two elements of a group lie in one orbit of the conjugation action exactly when they are
conjugate. -/
theorem ConjAct.mk_eq_mk_iff_isConj {G : Type*} [Group G] {x y : G} :
    (Quotient.mk'' x : MulAction.orbitRel.Quotient (ConjAct G) G) = Quotient.mk'' y ↔
      IsConj x y :=
  Quotient.eq''.trans (by rw [ConjAct.orbitRel_conjAct])

namespace MulAut

/-- **Conjugation on a normal subgroup depends on the coset `g N` up to conjugacy in `N`**: if
`g₀⁻¹ g ∈ N`, conjugating `x ∈ N` by `g` and by `g₀` gives conjugate elements of `N`. -/
theorem isConj_conjNormal_of_inv_mul_mem {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {g₀ g : G} (h : g₀⁻¹ * g ∈ N) (x : N) : IsConj (conjNormal g x) (conjNormal g₀ x) := by
  -- Write `g = g₀ a` with `a ∈ N`; conjugation by `a` is inner on `N`.
  obtain ⟨a, rfl⟩ : ∃ a : N, g = g₀ * a := ⟨⟨g₀⁻¹ * g, h⟩, by simp⟩
  rw [map_mul, mul_apply]
  exact ((conjNormal g₀).toMonoidHom.map_isConj
    (isConj_iff.2 ⟨a, by rw [conjNormal_val, conj_apply]⟩)).symm

end MulAut

namespace MonoidHom

section MulAutAction

variable {G K : Type*} [Monoid G] [Monoid K]

/-- The **based action** of source automorphisms on homomorphisms, `φ • ρ = ρ ∘ φ⁻¹`. -/
instance instMulActionMulAut : MulAction (MulAut G) (G →* K) where
  smul φ ρ := ρ.comp φ.symm.toMonoidHom
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The based action is precomposition with the inverse automorphism. -/
theorem mulAut_smul_def (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ.symm.toMonoidHom :=
  rfl

/-- The based action on values. -/
@[simp]
theorem mulAut_smul_apply (φ : MulAut G) (ρ : G →* K) (x : G) : (φ • ρ) x = ρ (φ.symm x) :=
  rfl

/-- The based action is precomposition with the group inverse of the automorphism. -/
theorem mulAut_smul_eq_comp_inv (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ⁻¹.toMonoidHom :=
  rfl

end MulAutAction

section InnerAction

variable {G K : Type*} [Group G]

/-- An inner automorphism fixes a homomorphism exactly when the image of the conjugating element
commutes with the whole image. -/
theorem conj_smul_eq_self_iff [Monoid K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = ρ ↔ ∀ x : G, Commute (ρ g) (ρ x) := by
  rw [MonoidHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  -- `(MulAut.conj g • ρ) x = ρ g⁻¹ * ρ x * ρ g`. The target `K` is only a monoid, so `ρ g⁻¹` is
  -- cancelled as the inverse of the unit `ρ.toHomUnits g`.
  have h : ρ g⁻¹ = ↑(ρ.toHomUnits g)⁻¹ := by rw [← map_inv, coe_toHomUnits]
  rw [commute_iff_eq, eq_comm (a := ρ g * ρ x)]
  simp [h, mul_assoc, Units.inv_mul_eq_iff_eq_mul]

/-- All inner automorphisms fix a homomorphism exactly when its values commute pairwise. -/
theorem forall_conj_smul_eq_self_iff [Monoid K] (ρ : G →* K) :
    (∀ g : G, MulAut.conj g • ρ = ρ) ↔ ∀ a b : G, Commute (ρ a) (ρ b) := by
  simp only [conj_smul_eq_self_iff]

/-- For a commutative target, inner automorphisms act trivially on homomorphisms. -/
@[simp]
theorem conj_smul_eq_self_of_commMonoid [CommMonoid K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = ρ :=
  (conj_smul_eq_self_iff g ρ).mpr fun _ ↦ Commute.all _ _

/-- An inner automorphism acts on homomorphisms into a group by conjugation in the target:
`MulAut.conj g • ρ = conj (ρ g)⁻¹ ∘ ρ`. -/
theorem conj_smul [Group K] (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = (MulAut.conj (ρ g)⁻¹).toMonoidHom.comp ρ := by
  ext x
  simp [mul_assoc]

end InnerAction

section ConjugacyClass

variable {G G' K : Type*} [Monoid G] [Monoid G'] [Group K]

/-- The conjugation action on monoid homomorphisms acts in the codomain. -/
instance instConjActMulAction : MulAction (ConjAct K) (G →* K) where
  smul k ρ := (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ
  one_smul ρ := by
    ext x
    -- Expand the action field in its unit law before the instance is available.
    change (MulAut.conj (ConjAct.ofConjAct (1 : ConjAct K))) (ρ x) = ρ x
    simp
  mul_smul k l ρ := by
    ext x
    -- Expand both uses of the action field to compare the composed conjugating maps.
    change MulAut.conj (ConjAct.ofConjAct (k * l)) (ρ x) =
      MulAut.conj (ConjAct.ofConjAct k) (MulAut.conj (ConjAct.ofConjAct l) (ρ x))
    simp [mul_assoc]

/-- Conjugating a homomorphism is conjugating its values. -/
theorem conjAct_smul_def (k : ConjAct K) (ρ : G →* K) :
    k • ρ = (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp ρ := rfl

/-- The based action of source automorphisms commutes with conjugation in the target. -/
instance instSMulCommClassMulAutConjAct : SMulCommClass (MulAut G) (ConjAct K) (G →* K) where
  smul_comm _ _ _ := rfl

/-- Monoid homomorphisms modulo simultaneous conjugation in the codomain. -/
abbrev ConjugacyClass (G K : Type*) [Monoid G] [Group K] :=
  MulAction.orbitRel.Quotient (ConjAct K) (G →* K)

/-- The conjugacy class of a homomorphism. -/
def conjugacyClass (ρ : G →* K) : ConjugacyClass G K := Quotient.mk _ ρ

/-- The orbit of a homomorphism under conjugation in the codomain is its conjugacy class. -/
theorem quotient_mk_eq_conjugacyClass (ρ : G →* K) :
    Quotient.mk (MulAction.orbitRel (ConjAct K) (G →* K)) ρ = ρ.conjugacyClass :=
  (rfl)

/-- Equality of classes is conjugacy by a single codomain element. -/
theorem conjugacyClass_eq_iff {ρ σ : G →* K} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ ∃ k : K, ρ = (MulAut.conj k).toMonoidHom.comp σ := by
  rw [conjugacyClass, conjugacyClass, Quotient.eq]
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.ofConjAct k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.toConjAct k, by rw [conjAct_smul_def, ConjAct.ofConjAct_toConjAct, ← hk]⟩

/-- Two homomorphisms from `ℤ/Nℤ` are conjugate exactly when their values at the generator are. -/
theorem conjugacyClass_eq_iff_isConj_mzmod {N : ℕ} {ρ σ : Multiplicative (ZMod N) →* K} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ IsConj (ρ (.ofAdd 1)) (σ (.ofAdd 1)) := by
  rw [conjugacyClass_eq_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, ext_mzmod ?_⟩⟩
  simp [hk]

namespace ConjugacyClass

/-- A representative chosen from a conjugacy class has that conjugacy class. -/
@[simp]
theorem out_conjugacyClass (c : ConjugacyClass G K) :
    (Quotient.out c).conjugacyClass = c := by
  unfold conjugacyClass
  exact Quotient.out_eq c

/-- Prove a property of conjugacy classes by checking it on each representative. -/
@[elab_as_elim]
protected theorem induction_on {P : ConjugacyClass G K → Prop} (c : ConjugacyClass G K)
    (h : ∀ ρ : G →* K, P ρ.conjugacyClass) : P c :=
  Quotient.inductionOn c h

/-- Precomposition descends to a map on conjugacy classes. -/
def pullback (f : G' →* G) : ConjugacyClass G K → ConjugacyClass G' K :=
  Quotient.map (·.comp f) fun _ _ ⟨k, h⟩ ↦ ⟨k, congrArg (·.comp f) h⟩

/-- The pullback is given by precomposition on representatives. -/
@[simp]
theorem pullback_conjugacyClass (f : G' →* G) (ρ : G →* K) :
    pullback f ρ.conjugacyClass = (ρ.comp f).conjugacyClass := by
  unfold pullback conjugacyClass
  rfl

/-- Pullback along the identity leaves a conjugacy class unchanged. -/
@[simp]
theorem pullback_id (c : ConjugacyClass G K) : pullback (MonoidHom.id G) c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [pullback_conjugacyClass, comp_id]

/-- Pullback along a composite is successive pullback in the reverse order. -/
@[simp]
theorem pullback_comp {G'' : Type*} [Monoid G''] (f : G' →* G) (g : G'' →* G')
    (c : ConjugacyClass G K) :
    pullback (f.comp g) c = pullback g (pullback f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [pullback_conjugacyClass, comp_assoc]

section Postcomposition

variable {L : Type*} [Group L]

/-- Postcomposition by a target homomorphism sends conjugate representations
to conjugate representations. -/
def postcomp (f : K →* L) : ConjugacyClass G K → ConjugacyClass G L :=
  Quotient.map (f.comp ·) <| by
    rintro ρ σ ⟨k, rfl⟩
    refine ⟨ConjAct.toConjAct (f (ConjAct.ofConjAct k)), ?_⟩
    ext x
    simp [conjAct_smul_def]

/-- On a representative, the map of conjugacy classes postcomposes by the target homomorphism. -/
@[simp]
theorem postcomp_conjugacyClass (f : K →* L) (ρ : G →* K) :
    postcomp f ρ.conjugacyClass = (f.comp ρ).conjugacyClass := by
  unfold postcomp conjugacyClass
  rfl

/-- Postcomposition by the identity fixes every conjugacy class. -/
@[simp]
theorem postcomp_id (c : ConjugacyClass G K) : postcomp (MonoidHom.id K) c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [postcomp_conjugacyClass, MonoidHom.id_comp]

/-- Postcomposition along a composite agrees with successive postcomposition. -/
@[simp]
theorem postcomp_comp {L' : Type*} [Group L'] (f : K →* L) (g : L →* L')
    (c : ConjugacyClass G K) :
    postcomp (g.comp f) c = postcomp g (postcomp f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [postcomp_conjugacyClass, MonoidHom.comp_assoc]

/-- Postcomposition in the target commutes with pullback in the source. -/
theorem postcomp_pullback (f : K →* L) (g : G' →* G) (c : ConjugacyClass G K) :
    postcomp f (pullback g c) = pullback g (postcomp f c) := by
  refine c.induction_on fun ρ ↦ ?_
  simp only [postcomp_conjugacyClass, pullback_conjugacyClass, MonoidHom.comp_assoc]

/-- A homomorphism is conjugate to one with values in the subgroup `S` exactly when some conjugate
of it has all its values in `S`. -/
theorem mem_range_postcomp_subtype_iff {S : Subgroup K} {ρ : G →* K} :
    ρ.conjugacyClass ∈ Set.range (postcomp S.subtype) ↔ ∃ k : K, ∀ x, k * ρ x * k⁻¹ ∈ S := by
  constructor
  · rintro ⟨c, hc⟩
    revert hc
    refine c.induction_on fun σ hσ ↦ ?_
    rw [postcomp_conjugacyClass, conjugacyClass_eq_iff] at hσ
    obtain ⟨k, hk⟩ := hσ
    refine ⟨k, fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hk x
    simp only [comp_apply, Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply] at hx
    exact hx ▸ (σ x).property
  · rintro ⟨k, hk⟩
    refine ⟨(((MulAut.conj k).toMonoidHom.comp ρ).codRestrict S hk).conjugacyClass, ?_⟩
    rw [postcomp_conjugacyClass, conjugacyClass_eq_iff]
    exact ⟨k, MonoidHom.ext fun x ↦ by simp⟩

/-- The inclusion of a subgroup `S` is injective on conjugacy classes of homomorphisms exactly when
any two conjugate homomorphisms with values in `S` are conjugate by an element of `S`. -/
theorem postcomp_subtype_injective_iff {S : Subgroup K} :
    Function.Injective (postcomp S.subtype : ConjugacyClass G S → ConjugacyClass G K) ↔
      ∀ ρ σ : G →* K, (∀ x, ρ x ∈ S) → (∀ x, σ x ∈ S) → ρ.conjugacyClass = σ.conjugacyClass →
        ∃ k ∈ S, ρ = (MulAut.conj k).toMonoidHom.comp σ := by
  constructor
  · intro h ρ σ hρ hσ hρσ
    obtain ⟨k, hk⟩ := conjugacyClass_eq_iff.mp <| @h (ρ.codRestrict S hρ).conjugacyClass
      (σ.codRestrict S hσ).conjugacyClass <| by
        rw [postcomp_conjugacyClass, postcomp_conjugacyClass]
        convert hρσ <;> ext <;> simp
    exact ⟨k, k.property, MonoidHom.ext fun x ↦ by
      simpa using congrArg Subtype.val (DFunLike.congr_fun hk x)⟩
  · refine fun h c d ↦ c.induction_on fun ρ ↦ d.induction_on fun σ hρσ ↦ ?_
    rw [postcomp_conjugacyClass, postcomp_conjugacyClass] at hρσ
    obtain ⟨k, hkS, hk⟩ := h _ _ (fun x ↦ (ρ x).property) (fun x ↦ (σ x).property) hρσ
    exact conjugacyClass_eq_iff.mpr ⟨⟨k, hkS⟩, MonoidHom.ext fun x ↦ Subtype.ext <| by
      simpa using DFunLike.congr_fun hk x⟩

end Postcomposition

/-- Pulling back along the inverse of an isomorphism and then along the isomorphism is the
identity. -/
theorem pullback_pullback_symm (e : G ≃* G') (c : ConjugacyClass G K) :
    pullback e.toMonoidHom (pullback e.symm.toMonoidHom c) = c := by
  rw [← pullback_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_symm_comp_toMonoidHom, pullback_id]

/-- Pulling back along an isomorphism and then along its inverse is the identity. -/
theorem pullback_symm_pullback (e : G ≃* G') (c : ConjugacyClass G' K) :
    pullback e.symm.toMonoidHom (pullback e.toMonoidHom c) = c := by
  rw [← pullback_comp, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_comp_toMonoidHom_symm, pullback_id]

/-- An isomorphism of source monoids transports conjugacy classes by precomposition
with its inverse. -/
def congr (e : G ≃* G') : ConjugacyClass G K ≃ ConjugacyClass G' K where
  toFun := pullback e.symm.toMonoidHom
  invFun := pullback e.toMonoidHom
  left_inv := pullback_pullback_symm e
  right_inv := pullback_symm_pullback e

/-- Transport along an isomorphism evaluates by pulling back along its inverse. -/
theorem congr_apply (e : G ≃* G') (c : ConjugacyClass G K) :
    congr e c = pullback e.symm.toMonoidHom c := by
  unfold congr
  rfl

/-- On representatives, transport is precomposition with the inverse isomorphism. -/
@[simp]
theorem congr_conjugacyClass (e : G ≃* G') (ρ : G →* K) :
    congr e ρ.conjugacyClass = (ρ.comp e.symm.toMonoidHom).conjugacyClass := by
  rw [congr_apply, pullback_conjugacyClass]

/-- Identity transport fixes every conjugacy class. -/
@[simp]
theorem congr_refl : congr (K := K) (MulEquiv.refl G) = Equiv.refl _ := by
  ext c
  rw [congr_apply, MulEquiv.refl_symm, MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl,
    pullback_id, Equiv.refl_apply]

/-- Transport along a composite is successive transport. -/
@[simp]
theorem congr_trans {G'' : Type*} [Monoid G''] (e : G ≃* G') (f : G' ≃* G'') :
    congr (K := K) (e.trans f) = (congr e).trans (congr f) := by
  have h : (e.trans f).symm.toMonoidHom = e.symm.toMonoidHom.comp f.symm.toMonoidHom :=
    MonoidHom.ext fun _ ↦ MulEquiv.symm_trans_apply e f _
  ext c
  rw [congr_apply, h, pullback_comp, Equiv.trans_apply, congr_apply, congr_apply]

/-- Reversing an isomorphism inverts its transport on conjugacy classes. -/
@[simp]
theorem congr_symm (e : G ≃* G') : congr (K := K) e.symm = (congr e).symm := by
  ext c
  rw [eq_comm, Equiv.symm_apply_eq, congr_apply, congr_apply, MulEquiv.symm_symm,
    pullback_symm_pullback]

/-- Postcomposition in the target commutes with transport along a source isomorphism. -/
theorem postcomp_congr {L : Type*} [Group L] (f : K →* L) (e : G ≃* G')
    (c : ConjugacyClass G K) : postcomp f (congr e c) = congr e (postcomp f c) := by
  rw [congr_apply, congr_apply, postcomp_pullback]

/-- The left action of source automorphisms on classes is precomposition by the inverse. -/
instance : MulAction (MulAut G) (ConjugacyClass G K) where
  smul φ := pullback φ.symm.toMonoidHom
  one_smul c := pullback_id c
  mul_smul φ ψ c := pullback_comp ψ.symm.toMonoidHom φ.symm.toMonoidHom c

/-- Source automorphisms act by pullback along their inverses. -/
theorem smul_def (φ : MulAut G) (c : ConjugacyClass G K) :
    φ • c = pullback φ.symm.toMonoidHom c := (rfl)

/-- The quotient map from homomorphisms to conjugacy classes is equivariant for source
automorphisms. -/
@[simp]
theorem smul_conjugacyClass (φ : MulAut G) (ρ : G →* K) :
    φ • ρ.conjugacyClass = (φ • ρ).conjugacyClass :=
  pullback_conjugacyClass _ _

/-- Postcomposition in the target commutes with the action of source automorphisms. -/
theorem postcomp_smul {L : Type*} [Group L] (f : K →* L) (φ : MulAut G)
    (c : ConjugacyClass G K) : postcomp f (φ • c) = φ • postcomp f c := by
  rw [smul_def, smul_def, postcomp_pullback]

/-- The conjugacy orbit of the trivial homomorphism is a singleton. -/
@[simp]
theorem orbit_conjugacyClass_one (H : Subgroup (MulAut G)) :
    MulAction.orbit H (1 : G →* K).conjugacyClass = {(1 : G →* K).conjugacyClass} := by
  ext c
  constructor
  · rintro ⟨φ, rfl⟩
    simp [Subgroup.smul_def, mulAut_smul_def]
  · rintro rfl
    exact MulAction.mem_orbit_self _

/-- An inner automorphism acts trivially on conjugacy classes. -/
@[simp]
theorem conj_smul {G : Type*} [Group G] (g : G) (c : ConjugacyClass G K) :
    MulAut.conj g • c = c := by
  refine c.induction_on fun ρ ↦ ?_
  rw [smul_conjugacyClass, conjugacyClass_eq_iff]
  refine ⟨(ρ g)⁻¹, ?_⟩
  ext x
  simp

/-- Transport of source groups along an inner automorphism is trivial on representation classes. -/
@[simp]
theorem congr_conj {G : Type*} [Group G] (g : G) :
    congr (K := K) (MulAut.conj g) = Equiv.refl (ConjugacyClass G K) := by
  ext c
  rw [congr_apply, ← smul_def]
  exact conj_smul g c

end ConjugacyClass

end ConjugacyClass

variable {G M : Type*} [Group G] [CommMonoid M] {N : Subgroup G} [N.Normal]

/-- **Conjugation by an element of a normal subgroup does not move a homomorphism from that
subgroup to a commutative monoid**: conjugate elements have the same image in a commutative
target. -/
@[simp]
theorem map_conjNormal_val (ψ : N →* M) (a x : N) : ψ (MulAut.conjNormal (a : G) x) = ψ x := by
  have h : IsConj x (MulAut.conjNormal (a : G) x) :=
    isConj_iff.mpr ⟨a, by rw [MulAut.conjNormal_val, MulAut.conj_apply]⟩
  exact (isConj_iff_eq.mp (ψ.map_isConj h)).symm

/-- **A homomorphism from a normal subgroup to a commutative monoid, composed with conjugation by
`g`, depends only on the coset `g N`**: it agrees at `g` and `g₀` when `g₀⁻¹ g ∈ N`. -/
theorem map_conjNormal_eq_of_inv_mul_mem (ψ : N →* M) {g₀ g : G} (h : g₀⁻¹ * g ∈ N) (x : N) :
    ψ (MulAut.conjNormal g x) = ψ (MulAut.conjNormal g₀ x) :=
  isConj_iff_eq.mp (ψ.map_isConj (MulAut.isConj_conjNormal_of_inv_mul_mem h x))

end MonoidHom

namespace MulAut

section ConjNormal

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- **The kernel of conjugation on a normal subgroup is its centralizer.** -/
theorem ker_conjNormal :
    (conjNormal : G →* MulAut N).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  simp only [MonoidHom.mem_ker, MulEquiv.ext_iff, one_apply, Subtype.ext_iff, conjNormal_apply,
    mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subtype.forall]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- Conjugation by an element of a normal subgroup `N` is the inner automorphism of `N` it
defines. -/
@[simp]
theorem conjNormal_comp_subtype :
    (conjNormal : G →* MulAut N).comp N.subtype = (conj : N →* MulAut N) :=
  MonoidHom.ext fun _ ↦ conjNormal_val

/-- **Conjugation carries a normal subgroup onto its inner automorphisms.** -/
theorem map_conjNormal_self_eq_range_conj :
    N.map (conjNormal : G →* MulAut N) = (conj : N →* MulAut N).range := by
  rw [← conjNormal_comp_subtype, MonoidHom.range_comp, N.range_subtype]

end ConjNormal

/-- **Powers of `x` conjugate a normal subgroup modulo `x ^ l`.** If `x ^ l ∈ N`, then for
`i j : Fin l` conjugation by `x ^ j` followed by `x ^ i` is conjugation by `x ^ (i + j)` (the sum
taken in `Fin l`) followed by the inner automorphism of `N` by `(x ^ l) ^ ((i + j) / l)`. -/
theorem conjNormal_pow_conjNormal_pow {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {l : ℕ}
    {x : G} (hx : x ^ l ∈ N) (h : N) (i j : Fin l) :
    conjNormal (x ^ (i : ℕ)) (conjNormal (x ^ (j : ℕ)) h) =
      (⟨x ^ l, hx⟩ : N) ^ (((i : ℕ) + j) / l) * conjNormal (x ^ ((i + j : Fin l) : ℕ)) h *
        ((⟨x ^ l, hx⟩ : N) ^ (((i : ℕ) + j) / l))⁻¹ := by
  apply Subtype.ext
  have hpow : x ^ (i : ℕ) * x ^ (j : ℕ) =
      (x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ) := by
    rw [← pow_add, ← pow_mul, ← pow_add, Fin.val_add, Nat.div_add_mod]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, SubmonoidClass.coe_pow, conjNormal_apply]
  calc
    x ^ (i : ℕ) * (x ^ (j : ℕ) * (h : G) * (x ^ (j : ℕ))⁻¹) * (x ^ (i : ℕ))⁻¹ =
        (x ^ (i : ℕ) * x ^ (j : ℕ)) * (h : G) * (x ^ (i : ℕ) * x ^ (j : ℕ))⁻¹ := by group
    _ = ((x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ)) * (h : G) *
          ((x ^ l) ^ (((i : ℕ) + j) / l) * x ^ ((i + j : Fin l) : ℕ))⁻¹ := by rw [hpow]
    _ = (x ^ l) ^ (((i : ℕ) + j) / l) * (x ^ ((i + j : Fin l) : ℕ) * (h : G) *
          (x ^ ((i + j : Fin l) : ℕ))⁻¹) * ((x ^ l) ^ (((i : ℕ) + j) / l))⁻¹ := by group

/-- Conjugating a normal subgroup twice by an element `c` with `c * c = 1` is the identity. -/
theorem conjNormal_conjNormal_of_mul_self_eq_one {G : Type*} [Group G] {N : Subgroup G}
    [N.Normal] {c : G} (hc : c * c = 1) (h : N) : conjNormal c (conjNormal c h) = h := by
  rw [← mul_apply, ← map_mul, hc, map_one, one_apply]

end MulAut

namespace Subgroup

/-- Ambient conjugation on a normal subgroup `W` preserves the restriction to `W` of any
normal subgroup `U`. -/
@[simp]
theorem map_conjNormal_subgroupOf {G : Type*} [Group G] {U W : Subgroup G}
    [U.Normal] [W.Normal] (g : G) :
    (U.subgroupOf W).map (MulAut.conjNormal (H := W) g : W →* W) = U.subgroupOf W := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  ext x
  simp only [mem_map_equiv, mem_subgroupOf, MulAut.conjNormal_symm_apply]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using ‹U.Normal›.conj_mem _ hx g,
    fun hx ↦ ‹U.Normal›.conj_mem' _ hx g⟩

open scoped Pointwise

section ConjugationAction

open scoped IsMulCommutative

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Conjugation by the ambient group on a normal subgroup. -/
@[instance_reducible]
def conjugationAction : MulDistribMulAction G N :=
  MulDistribMulAction.compHom N (MulAut.conjNormal (H := N))

attribute [local instance] conjugationAction

@[simp]
theorem coe_conjugationAction_smul (g : G) (n : N) :
    ((g • n : N) : G) = g * n * g⁻¹ := (rfl)

variable {N} [IsMulCommutative N]

/-- Conjugation by an element of an abelian normal subgroup is trivial on that subgroup. -/
@[simp]
theorem conjugationAction_coe_smul (n m : N) : (n : G) • m = m := by
  apply Subtype.ext
  rw [coe_conjugationAction_smul, ← coe_mul, ← coe_inv, ← coe_mul]
  simp

end ConjugationAction

/-- Conjugating an element and a subgroup by the same inverse preserves membership. -/
@[simp]
theorem inv_mul_mul_mem_conjAct_smul_iff {G : Type*} [Group G] (g x : G) (H : Subgroup G) :
    g⁻¹ * x * g ∈ (ConjAct.toConjAct g)⁻¹ • H ↔ x ∈ H := by
  simpa only [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv] using
    (smul_mem_pointwise_smul_iff (a := (ConjAct.toConjAct g)⁻¹) (S := H) (x := x))

/-- An element lies in the conjugate `g H g⁻¹` iff conjugating it back by `g` lands in `H`. -/
theorem mem_conjAct_smul_iff {G : Type*} [Group G] {H : Subgroup G} {g x : G} :
    x ∈ ConjAct.toConjAct g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
    inv_inv]

/-- A subgroup `K` is the conjugate `g H g⁻¹` iff, for every `x`, the conjugate `g * x * g⁻¹` lies
in `K` exactly when `x` lies in `H`. -/
theorem eq_conjAct_smul_iff {G : Type*} [Group G] {H K : Subgroup G} {g : G} :
    K = ConjAct.toConjAct g • H ↔ ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ H := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x
    simp [mem_conjAct_smul_iff, mul_assoc]
  · ext x
    rw [mem_conjAct_smul_iff, ← h]
    simp [mul_assoc]

/-- **An element commuting with `c` lies in the conjugate `c H c⁻¹` exactly when it lies in
`H`**, since conjugation by `c` fixes it. In particular a central element of `H` lies in each of
its conjugates. -/
theorem mem_conjAct_smul_iff_of_commute {G : Type*} [Group G] {H : Subgroup G} {c z : G}
    (hz : Commute c z) : z ∈ ConjAct.toConjAct c • H ↔ z ∈ H := by
  rw [mem_conjAct_smul_iff, hz.inv_mul_cancel]

/-- **Conjugation does not change the image in a commutative group**: for a homomorphism `f` to
a commutative group, the conjugate `g H g⁻¹` has the same image as `H`, since `f (g x g⁻¹) = f x`.
For instance, conjugate subgroups of `GL_n(R)` have the same determinant image. -/
@[simp]
theorem map_conjAct_smul {G M : Type*} [Group G] [CommGroup M] (H : Subgroup G) (f : G →* M)
    (g : ConjAct G) : (g • H).map f = H.map f := by
  ext y
  simp only [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_pointwise_smul_iff_inv_smul_mem] at hx
    exact ⟨_, hx, by simp [ConjAct.smul_def]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, smul_mem_pointwise_smul _ _ _ hx, by simp [ConjAct.smul_def, mul_inv_cancel_comm]⟩

/-- Conjugating a subgroup is the same as mapping it by the inner automorphism. -/
theorem conjAct_smul_eq_map {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  -- The endomorphism associated to the conjugation action of `g` is `MulAut.conj g`.
  rw [Subgroup.pointwise_smul_def]
  rfl

/-- The conjugate `g ⟨x⟩ g⁻¹` of a cyclic subgroup is the cyclic subgroup generated by the
conjugate `g x g⁻¹`. -/
theorem conjAct_smul_zpowers {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • zpowers x = zpowers (g * x * g⁻¹) := by
  rw [pointwise_smul_def]
  exact MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x

/-- The inclusion of a normal subgroup `H` into a larger normal subgroup `K` commutes with the
conjugation actions of `ConjAct G` on `H` and on `K`. -/
theorem inclusion_conj_smul {G : Type*} [Group G] {H K : Subgroup G} [H.Normal] [K.Normal]
    (h : H ≤ K) (g : ConjAct G) (x : H) : inclusion h (g • x) = g • inclusion h x :=
  Subtype.ext <| by
    rw [coe_inclusion, ConjAct.Subgroup.val_conj_smul, ConjAct.Subgroup.val_conj_smul,
      coe_inclusion]

/-- Conjugation only sees `g` modulo the normalizer on the right: `(gh)Γ(gh)⁻¹ = gΓg⁻¹`
whenever `h` normalizes `Γ`. Membership in `Γ` itself is the special case
`Subgroup.le_normalizer`. -/
theorem conjAct_smul_mul_right_of_mem_normalizer {G : Type*} [Group G] (Γ : Subgroup G) (g : G)
    {h : G} (hh : h ∈ normalizer Γ) :
    ConjAct.toConjAct (g * h) • Γ = ConjAct.toConjAct g • Γ := by
  rw [map_mul, ← smul_smul, conjAct_pointwise_smul_eq_self hh]

/-- Left multiplication of the base point by anything normalizing `Γ₁` conjugates the
stabilizer by it: `x` stabilizes `hg` exactly when `h⁻¹xh` stabilizes `g`. Membership in `Γ₁`
itself is the special case `Subgroup.le_normalizer`.

The conjugating automorphism of `↥Γ₁` is `Subgroup.normalizerMonoidHom`, which is defined for
exactly this: `MulAut.conj h` would need `h` to be an element of `Γ₁`. -/
theorem subgroupOf_conjAct_smul_mul_left_of_mem_normalizer {G : Type*} [Group G]
    (Γ₁ Γ₂ : Subgroup G) (g : G) (h : normalizer (Γ₁ : Set G)) :
    (ConjAct.toConjAct ((h : G) * g) • Γ₂).subgroupOf Γ₁ =
      ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map
        (Γ₁.normalizerMonoidHom h).toMonoidHom := by
  ext x
  rw [mem_map_equiv]
  simp only [mem_subgroupOf, mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv,
    ConjAct.ofConjAct_toConjAct, inv_inv, normalizerMonoidHom_apply_symm_apply_coe]
  -- Both sides are membership of the *same* element of `Γ₂`, written with different
  -- bracketing: `(hg)⁻¹x(hg)` versus `g⁻¹(h⁻¹xh)g`. Reassociating proves that identity; the
  -- `iff` is then congruence along it, so no rewriting has to find a redex.
  exact iff_of_eq (congrArg (· ∈ Γ₂) (by simp only [mul_inv_rev, mul_assoc]))

end Subgroup

/-- The automorphism induced by an ambient element intertwines the restricted action of a
normal subgroup with the action transported by conjugation on that subgroup. -/
theorem TauCeti.toMulAut_trans_conjNormal {B Γ : Type*} [Group B] [Monoid Γ]
    [MulDistribMulAction B Γ] {A : Subgroup B} [A.Normal] (b : B) (a : A) :
    (MulDistribMulAction.toMulAut A Γ a).trans (MulDistribMulAction.toMulAut B Γ b) =
      (MulDistribMulAction.toMulAut B Γ b).trans
        (MulDistribMulAction.toMulAut A Γ (MulAut.conjNormal b a)) := by
  ext g
  simp [MulAut.conjNormal_apply, Subgroup.smul_def, mul_smul]

namespace TauCeti.MulAction

open scoped Pointwise

/-- **Orbits of conjugate subgroups correspond under translation**: if `H'` is the conjugate
`g H g⁻¹` of `H`, then `g • x` and `g • y` lie in the same `H'`-orbit exactly when `x` and `y` lie
in the same `H`-orbit. -/
theorem orbitRel_smul_smul_iff_of_conjAct_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} {g : G} (h : ConjAct.toConjAct g • H = H') (x y : X) :
    _root_.MulAction.orbitRel H' X (g • x) (g • y) ↔ _root_.MulAction.orbitRel H X x y := by
  subst h
  simp only [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff, Subtype.exists,
    Subgroup.mk_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨g⁻¹ * k * g, hk, ?_⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨g * k * g⁻¹, ?_, ?_⟩⟩
  · rw [mul_smul, mul_smul, hkx, inv_smul_smul]
  · simpa [mul_assoc] using hk
  · rw [mul_smul, mul_smul, inv_smul_smul, hkx]

/-- **Orbits of conjugate subgroups are translates**: if `H'` is the conjugate `g H g⁻¹` of `H`,
then the `H'`-orbit of `g • x` is the translate by `g` of the `H`-orbit of `x`. -/
theorem orbit_smul_of_conjAct_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} {g : G} (h : ConjAct.toConjAct g • H = H') (x : X) :
    _root_.MulAction.orbit H' (g • x) = g • _root_.MulAction.orbit H x := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← _root_.MulAction.orbitRel_apply,
    ← _root_.MulAction.orbitRel_apply, ← orbitRel_smul_smul_iff_of_conjAct_smul_eq h,
    smul_inv_smul]

open _root_.MulAction in
/-- For a normal subgroup `N`, the stabilizer of `g • a` in `N` is the conjugate by `g` of the
stabilizer of `a` in `N`. This is the form of `MulAction.stabilizer_smul_eq_stabilizer_map_conj`
for the action of a normal subgroup. -/
theorem stabilizer_smul_eq_conjNormal_smul {G X : Type*} [Group G] [MulAction G X]
    {N : Subgroup G} [N.Normal] (g : G) (a : X) :
    stabilizer N (g • a) = (MulAut.conjNormal g : MulAut N) • stabilizer N a := by
  ext n
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.smul_def, mul_smul,
    inv_smul_eq_iff]

end TauCeti.MulAction

open _root_.MulAction in
/-- **A point stabilizer acts faithfully by conjugation on a transitive normal subgroup**: for a
faithful action and a normal subgroup `N` acting transitively, conjugation
`stabilizer G x →* MulAut N` is injective. -/
theorem Subgroup.stabilizer_conjNormal_injective {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] (N : Subgroup G) [N.Normal] [IsPretransitive N X] (x : X) :
    Function.Injective ((MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype) := by
  refine (injective_iff_map_eq_one _).mpr fun h hh ↦
    Subtype.ext (eq_of_smul_eq_smul (α := X) fun y ↦ ?_)
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype] at hh
  obtain ⟨n, rfl⟩ := exists_smul_eq N x y
  have hcomm : (h : G) * n = n * h :=
    (Subgroup.mem_centralizer_iff.1 ((MulAut.ker_conjNormal N).le hh) n n.property).symm
  rw [OneMemClass.coe_one, subgroup_smul_def, ← mul_smul, hcomm, mul_smul,
    mem_stabilizer_iff.mp h.property, one_smul]

namespace TauCeti

/-- The type `G` with the action of `G` by conjugation. It is separate from `G`, on which `G`
acts by multiplication, and from `ConjAct G`, which is the acting group. -/
@[expose] def ConjPoint (G : Type*) : Type _ := G

namespace ConjPoint

variable {G : Type*}

/-- An element of `G` as a point of the conjugation action. -/
def toPoint : G ≃ ConjPoint G := Equiv.refl G

variable [Group G]

/-- The action of `G` on `ConjPoint G` by conjugation. -/
instance instMulAction : MulAction G (ConjPoint G) :=
  MulAction.compHom G (MulAut.conj (G := G))

/-- An element acts on a point by conjugation. -/
@[simp]
theorem smul_toPoint (x y : G) : x • toPoint y = toPoint (x * y * x⁻¹) := (rfl)

/-- The stabilizer of a point for the conjugation action is the centralizer of the element. -/
@[simp]
theorem stabilizer_toPoint (g : G) :
    MulAction.stabilizer G (toPoint g) = Subgroup.centralizer {g} := by
  ext x
  rw [MulAction.mem_stabilizer_iff, smul_toPoint, toPoint.apply_eq_iff_eq, mul_inv_eq_iff_eq_mul,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]

/-- Two points lie in one orbit of the conjugation action exactly when the elements are
conjugate. -/
theorem orbitRel_toPoint_iff {x y : G} :
    MulAction.orbitRel G (ConjPoint G) (toPoint x) (toPoint y) ↔ IsConj x y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, isConj_comm, isConj_iff]
  exact exists_congr fun c ↦ by rw [smul_toPoint, toPoint.apply_eq_iff_eq]

end ConjPoint

end TauCeti

namespace MonoidHom

open TauCeti

variable {G G' : Type*} [Group G] [Group G']

/-- A homomorphism `f` is equivariant along itself for the actions by conjugation. -/
def conjPointMap (f : G →* G') : ConjPoint G →ₑ[f] ConjPoint G' where
  toFun p := ConjPoint.toPoint (f (ConjPoint.toPoint.symm p))
  map_smul' x p := by
    obtain ⟨y, rfl⟩ := ConjPoint.toPoint.surjective p
    simp only [ConjPoint.smul_toPoint, Equiv.symm_apply_apply, map_mul, map_inv]

/-- The value of `conjPointMap f` at an element. -/
@[simp]
theorem conjPointMap_toPoint (f : G →* G') (x : G) :
    f.conjPointMap (ConjPoint.toPoint x) = ConjPoint.toPoint (f x) := (rfl)

end MonoidHom
