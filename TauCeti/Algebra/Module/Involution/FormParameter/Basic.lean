/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution

/-!
# Form parameters

Let `J` be a module with involution on `M` over a ring `R`. Quadratic, even and symmetric
`M`-valued forms differ in where the "diagonal" of a form takes its values: in the coinvariants
`M / (m - J m)`, in the norms `m + J m`, or in the invariants of `J`. A *form parameter* describes
all possible targets at once. It is an abelian group `Q` with a multiplicative action of `R`,
together with equivariant additive maps

`M --transfer--> Q --restriction--> M`,

the first constant on the orbits of `J` and the second with values fixed by `J`, whose composite is
the norm `m ↦ m + J m`. The action of `R` on `Q` need not be additive in `R`: it is quadratic, with
cross-effect `(r + s) x - r x - s x = transfer ((r ⊗ s) • restriction x)`.

The notion goes back to Bak. In the present terms, his form parameters are the subgroups `S` of `M`
which are stable under the diagonal action, contain the elements `m - J m` and are killed by the
norm. The refinement of a quadratic form in his sense takes values in the quotient `M / S`, so his
parameters correspond to the form parameters with surjective transfer, which range from the
quadratic to the even one. Those with injective restriction, which range from the even to the
symmetric one, are given by the stable subgroups of the invariants which contain the norms
(`TauCeti.ModuleWithInvolution.FormParameter.ofAddSubgroup`). The generality used here, in which the
transfer need not be surjective nor the restriction injective, is that of Schlichting. For `M = ℤ`
with the trivial involution, form parameters are special cases of the quadratic modules of Baues.

The hermitian forms with values in a form parameter are defined in
`TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Basic`, and computed on free modules,
direct sums and retracts in
`TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition`.

## Main definitions

* `TauCeti.ModuleWithInvolution.FormParameter J Q`: a form parameter for `J` on the
  additive commutative monoid `Q`, in practice an abelian group.
* `TauCeti.ModuleWithInvolution.FormParameter.Hom`: morphisms of form parameters.
* `TauCeti.ModuleWithInvolution.FormParameter.Hom.inverse`: the inverse of a bijective morphism.
* `TauCeti.ModuleWithInvolution.FormParameter.quadratic`,
  `TauCeti.ModuleWithInvolution.FormParameter.even`,
  `TauCeti.ModuleWithInvolution.FormParameter.symmetric`: the form parameters on the coinvariants,
  the norms and the invariants of `J`.

## Main results

* The quadratic form parameter is initial and the symmetric one is terminal: the instances of
  `Unique` on the morphisms out of the one, given by
  `TauCeti.ModuleWithInvolution.FormParameter.ofQuadratic`, and into the other, given by
  `TauCeti.ModuleWithInvolution.FormParameter.toSymmetric`.

## References

* A. Bak, *K-theory of forms*, Annals of Mathematics Studies 98, Princeton University Press, 1981.
* H.-J. Baues, *Quadratic functors and metastable homotopy*, J. Pure Appl. Algebra 91 (1994),
  49–107.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark 1.3.17.
* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273.
-/

public section

namespace TauCeti.ModuleWithInvolution

variable {R M : Type*} [Semiring R]

section AddCommMonoid

variable [AddCommMonoid M] [Module R M]

/-- A form parameter for a module with involution `J` on `M`, on the additive group or monoid `Q`: a
multiplicative action of `R` on `Q` and equivariant additive maps `transfer : M → Q` and
`restriction : Q → M`, compatible with the involution, whose composite is the norm `m ↦ m + J m`.
The action is quadratic in the scalar, with cross-effect determined by the two maps. -/
@[ext]
structure FormParameter (J : ModuleWithInvolution R M) (Q : Type*) [AddCommMonoid Q] where
  /-- The multiplicative action of `R`, which is not required to be additive in `R`. -/
  action : R →*₀ AddMonoid.End Q
  /-- The map `τ` from the coefficient, constant on the orbits of the involution. -/
  transfer : M →+ Q
  /-- The map `ρ` to the coefficient, with values fixed by the involution. -/
  restriction : Q →+ M
  transfer_involution (m : M) : transfer (J m) = transfer m
  apply_restriction (x : Q) : J (restriction x) = restriction x
  restriction_transfer (m : M) : restriction (transfer m) = J.norm m
  transfer_diagonalAction (r : R) (m : M) :
    transfer (J.diagonalAction r m) = action r (transfer m)
  restriction_action (r : R) (x : Q) :
    restriction (action r x) = J.diagonalAction r (restriction x)
  action_add_apply (r s : R) (x : Q) :
    action (r + s) x = action r x + action s x + transfer (r • J.secondAction s (restriction x))

namespace FormParameter

attribute [simp] transfer_involution apply_restriction restriction_transfer
  transfer_diagonalAction restriction_action

variable {J : ModuleWithInvolution R M} {Q Q' Q'' Q''' : Type*} [AddCommMonoid Q]
  [AddCommMonoid Q'] [AddCommMonoid Q''] [AddCommMonoid Q''']

/-! ### Morphisms -/

/-- A morphism of form parameters for `J`: an equivariant additive map compatible with the maps from
and to the coefficient. -/
structure Hom (Λ : J.FormParameter Q) (Λ' : J.FormParameter Q') extends Q →+ Q' where
  map_action' (r : R) (x : Q) : toFun (Λ.action r x) = Λ'.action r (toFun x)
  map_transfer' (m : M) : toFun (Λ.transfer m) = Λ'.transfer m
  restriction_map' (x : Q) : Λ'.restriction (toFun x) = Λ.restriction x

namespace Hom

variable {Λ : J.FormParameter Q} {Λ' : J.FormParameter Q'} {Λ'' : J.FormParameter Q''}
  {Λ''' : J.FormParameter Q'''}

instance : FunLike (Λ.Hom Λ') Q Q' where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (Λ.Hom Λ') Q Q' where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

@[ext]
theorem ext {f g : Λ.Hom Λ'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toAddMonoidHom (f : Λ.Hom Λ') : ⇑f.toAddMonoidHom = f :=
  (rfl)

@[simp]
theorem coe_mk (f : Q →+ Q') (h₁ h₂ h₃) : ⇑(⟨f, h₁, h₂, h₃⟩ : Λ.Hom Λ') = f :=
  (rfl)

@[simp]
theorem map_action (f : Λ.Hom Λ') (r : R) (x : Q) : f (Λ.action r x) = Λ'.action r (f x) :=
  f.map_action' r x

@[simp]
theorem map_transfer (f : Λ.Hom Λ') (m : M) : f (Λ.transfer m) = Λ'.transfer m :=
  f.map_transfer' m

@[simp]
theorem restriction_map (f : Λ.Hom Λ') (x : Q) : Λ'.restriction (f x) = Λ.restriction x :=
  f.restriction_map' x

variable (Λ) in
/-- The identity morphism of a form parameter. -/
def id : Λ.Hom Λ where
  toAddMonoidHom := AddMonoidHom.id Q
  map_action' _ _ := rfl
  map_transfer' _ := rfl
  restriction_map' _ := rfl

@[simp]
theorem id_apply (x : Q) : id Λ x = x :=
  (rfl)

/-- The composite `g ∘ f` of two morphisms of form parameters. -/
def comp (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') : Λ.Hom Λ'' where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_action' r x := by simp
  map_transfer' m := by simp
  restriction_map' x := by simp

@[simp]
theorem comp_apply (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') (x : Q) : g.comp f x = g (f x) :=
  (rfl)

@[simp]
theorem comp_id (f : Λ.Hom Λ') : f.comp (id Λ) = f := by
  ext; simp

@[simp]
theorem id_comp (f : Λ.Hom Λ') : (id Λ').comp f = f := by
  ext; simp

theorem comp_assoc (h : Λ''.Hom Λ''') (g : Λ'.Hom Λ'') (f : Λ.Hom Λ') :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext; simp

/-- The inverse of a bijective morphism of form parameters. -/
noncomputable def inverse (f : Λ.Hom Λ') (hf : Function.Bijective f) : Λ'.Hom Λ :=
  have h (x : Q') : f ((AddEquiv.ofBijective f hf).symm x) = x :=
    (AddEquiv.ofBijective f hf).apply_symm_apply x
  { toAddMonoidHom := (AddEquiv.ofBijective f hf).symm.toAddMonoidHom
    map_action' r x := hf.injective <| by simp [h]
    map_transfer' m := hf.injective <| by simp [h]
    restriction_map' x := by simp [← f.restriction_map, h] }

@[simp]
theorem apply_inverse_apply (f : Λ.Hom Λ') (hf : Function.Bijective f) (x : Q') :
    f (f.inverse hf x) = x :=
  -- By the definition of `inverse`, its underlying map is `(AddEquiv.ofBijective f hf).symm`.
  (AddEquiv.ofBijective f hf).apply_symm_apply x

@[simp]
theorem inverse_apply_apply (f : Λ.Hom Λ') (hf : Function.Bijective f) (x : Q) :
    f.inverse hf (f x) = x :=
  hf.injective <| f.apply_inverse_apply hf _

end Hom

end FormParameter

end AddCommMonoid

/-! ### The symmetric, even and quadratic form parameters -/

namespace FormParameter

variable [AddCommGroup M] [Module R M] (J : ModuleWithInvolution R M)

/-- The diagonal action of one scalar on a stable subgroup. -/
private def restrictMap (S : AddSubgroup M)
    (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S) (r : R) : AddMonoid.End S :=
  ((AddMonoidHom.ofClass (J.diagonalAction r)).comp S.subtype).codRestrict S
    fun m ↦ haction r m m.property

@[simp]
private theorem coe_restrictMap (S : AddSubgroup M)
    (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S) (r : R) (x : S) :
    (restrictMap J S haction r x : M) = J.diagonalAction r x :=
  rfl

/-- The diagonal action on a stable subgroup. -/
private def restrictAction (S : AddSubgroup M)
    (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S) : R →*₀ AddMonoid.End S where
  toFun := restrictMap J S haction
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' r s := by ext; simp

@[simp]
private theorem coe_restrictAction (S : AddSubgroup M)
    (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S) (r : R) (x : S) :
    (restrictAction J S haction r x : M) = J.diagonalAction r x :=
  coe_restrictMap J S haction r x

/-- The form parameter on a subgroup of the invariants which contains the norms and is stable under
the diagonal action; the restriction is the inclusion. -/
def ofAddSubgroup (S : AddSubgroup M) (hS : S ≤ J.invariants) (hnorm : J.norm.range ≤ S)
    (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S) : J.FormParameter S where
  action := restrictAction J S haction
  transfer := J.norm.codRestrict S fun m ↦ hnorm ⟨m, rfl⟩
  restriction := S.subtype
  transfer_involution m := by ext; simp
  apply_restriction x := J.mem_invariants.1 (hS x.property)
  restriction_transfer m := by simp
  transfer_diagonalAction r m := by ext; simp
  restriction_action r x := by simp
  action_add_apply r s x := by
    ext
    simp [J.diagonalAction_add_apply, norm_apply, J.mem_invariants.1 (hS x.property)]

section ofAddSubgroup

variable {J} {S : AddSubgroup M} (hS : S ≤ J.invariants) (hnorm : J.norm.range ≤ S)
  (haction : ∀ (r : R), ∀ m ∈ S, J.diagonalAction r m ∈ S)

@[simp]
theorem coe_ofAddSubgroup_action (r : R) (x : S) :
    ((ofAddSubgroup J S hS hnorm haction).action r x : M) = J.diagonalAction r x :=
  (rfl)

@[simp]
theorem coe_ofAddSubgroup_transfer (m : M) :
    ((ofAddSubgroup J S hS hnorm haction).transfer m : M) = J.norm m :=
  (rfl)

@[simp]
theorem ofAddSubgroup_restriction :
    (ofAddSubgroup J S hS hnorm haction).restriction = S.subtype :=
  (rfl)

@[simp]
theorem Hom.coe_apply_ofAddSubgroup {Q : Type*} [AddCommMonoid Q] {Λ : J.FormParameter Q}
    (f : Λ.Hom (ofAddSubgroup J S hS hnorm haction)) (x : Q) : (f x : M) = Λ.restriction x := by
  simpa using f.restriction_map x

end ofAddSubgroup

/-- The symmetric form parameter, on the invariants of the involution. -/
def symmetric : J.FormParameter J.invariants :=
  ofAddSubgroup J _ le_rfl J.range_norm_le_invariants fun r m hm ↦ by simp_all

@[simp]
theorem coe_symmetric_action (r : R) (x : J.invariants) :
    ((symmetric J).action r x : M) = J.diagonalAction r x :=
  (rfl)

@[simp]
theorem coe_symmetric_transfer (m : M) : ((symmetric J).transfer m : M) = J.norm m :=
  (rfl)

@[simp]
theorem symmetric_restriction : (symmetric J).restriction = J.invariants.subtype :=
  (rfl)

/-- The even form parameter, on the norms `m + J m`. -/
def even : J.FormParameter J.norm.range :=
  ofAddSubgroup J _ J.range_norm_le_invariants le_rfl <| by
    rintro r _ ⟨m, rfl⟩
    exact ⟨J.diagonalAction r m, by simp⟩

@[simp]
theorem coe_even_action (r : R) (x : J.norm.range) :
    ((even J).action r x : M) = J.diagonalAction r x :=
  (rfl)

@[simp]
theorem coe_even_transfer (m : M) : ((even J).transfer m : M) = J.norm m :=
  (rfl)

@[simp]
theorem even_restriction : (even J).restriction = J.norm.range.subtype :=
  (rfl)

theorem even_transfer_surjective : Function.Surjective (even J).transfer := by
  rintro ⟨_, m, rfl⟩
  exact ⟨m, by ext; simp⟩

/-- The diagonal action of one scalar on the coinvariants. -/
private def coinvariantsMap (r : R) : AddMonoid.End J.Coinvariants :=
  Coinvariants.lift J ((Coinvariants.mk J).comp (AddMonoidHom.ofClass (J.diagonalAction r)))
    fun m ↦ by simp [← apply_diagonalAction]

@[simp]
private theorem coinvariantsMap_mk (r : R) (m : M) :
    coinvariantsMap J r (Coinvariants.mk J m) = Coinvariants.mk J (J.diagonalAction r m) :=
  Coinvariants.lift_mk J _ _ m

/-- The diagonal action on the coinvariants. -/
private def coinvariantsAction : R →*₀ AddMonoid.End J.Coinvariants where
  toFun := coinvariantsMap J
  map_zero' := DFunLike.ext _ _ <| (Coinvariants.mk_surjective J).forall.2 fun m ↦ by simp
  map_one' := DFunLike.ext _ _ <| (Coinvariants.mk_surjective J).forall.2 fun m ↦ by simp
  map_mul' r s := DFunLike.ext _ _ <| (Coinvariants.mk_surjective J).forall.2 fun m ↦ by simp

@[simp]
private theorem coinvariantsAction_mk (r : R) (m : M) :
    coinvariantsAction J r (Coinvariants.mk J m) = Coinvariants.mk J (J.diagonalAction r m) :=
  coinvariantsMap_mk J r m

/-- The quadratic form parameter, on the coinvariants of the involution. -/
def quadratic : J.FormParameter J.Coinvariants where
  action := coinvariantsAction J
  transfer := Coinvariants.mk J
  restriction := Coinvariants.lift J J.norm J.norm_involution
  transfer_involution m := by simp
  apply_restriction x := by
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    simp
  restriction_transfer m := by simp
  transfer_diagonalAction r m := by simp
  restriction_action r x := by
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    simp
  action_add_apply r s x := by
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    have h : Coinvariants.mk J (s • J.secondAction r m) =
        Coinvariants.mk J (r • J.secondAction s (J m)) := by
      rw [← Coinvariants.mk_involution, apply_smul_secondAction]
    simp [diagonalAction_add_apply, norm_apply, h]

@[simp]
theorem quadratic_action_mk (r : R) (m : M) :
    (quadratic J).action r (Coinvariants.mk J m) = Coinvariants.mk J (J.diagonalAction r m) :=
  coinvariantsAction_mk J r m

@[simp]
theorem quadratic_transfer : (quadratic J).transfer = Coinvariants.mk J :=
  (rfl)

@[simp]
theorem quadratic_restriction_mk (m : M) :
    (quadratic J).restriction (Coinvariants.mk J m) = J.norm m :=
  Coinvariants.lift_mk J _ _ m

theorem quadratic_transfer_surjective : Function.Surjective (quadratic J).transfer :=
  Coinvariants.mk_surjective J

/-! ### The universal properties of the quadratic and symmetric form parameters -/

variable {J} {Q : Type*} [AddCommMonoid Q]

@[simp]
theorem Hom.coe_apply_symmetric {Λ : J.FormParameter Q} (f : Λ.Hom (symmetric J)) (x : Q) :
    (f x : M) = Λ.restriction x := by
  simpa using f.restriction_map x

@[simp]
theorem Hom.coe_apply_even {Λ : J.FormParameter Q} (f : Λ.Hom (even J)) (x : Q) :
    (f x : M) = Λ.restriction x := by
  simpa using f.restriction_map x

@[simp]
theorem Hom.map_coinvariants_mk {Λ : J.FormParameter Q} (f : (quadratic J).Hom Λ) (m : M) :
    f (Coinvariants.mk J m) = Λ.transfer m := by
  simpa using f.map_transfer m

/-- The restriction of a form parameter, as a morphism to the symmetric form parameter. -/
def toSymmetric (Λ : J.FormParameter Q) : Λ.Hom (symmetric J) where
  toAddMonoidHom := Λ.restriction.codRestrict J.invariants fun x ↦
    J.mem_invariants.2 (Λ.apply_restriction x)
  map_action' r x := by ext; simp
  map_transfer' m := by ext; simp
  restriction_map' x := by simp

/-- The symmetric form parameter is terminal. -/
instance (Λ : J.FormParameter Q) : Unique (Λ.Hom (symmetric J)) where
  default := Λ.toSymmetric
  uniq f := by
    ext
    simp

/-- The transfer of a form parameter, as a morphism from the quadratic form parameter. -/
def ofQuadratic (Λ : J.FormParameter Q) : (quadratic J).Hom Λ where
  toAddMonoidHom := Coinvariants.lift J Λ.transfer Λ.transfer_involution
  map_action' r x := by
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    simp
  map_transfer' m := by simp
  restriction_map' x := by
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    simp

/-- The quadratic form parameter is initial. -/
instance (Λ : J.FormParameter Q) : Unique ((quadratic J).Hom Λ) where
  default := Λ.ofQuadratic
  uniq f := by
    ext x
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective J x
    simp

end FormParameter

end TauCeti.ModuleWithInvolution
