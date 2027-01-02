/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Ker
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.GroupExtension.Splitting
public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Crossed cocycles and sections of semidirect products

Let a monoid `Γ` map to a group `Q` by `η : Γ →* Q`, and let `Q` act on a group `H` by
`β : Q →* MulAut H`. A crossed cocycle `c` for the pulled-back action `β ∘ η` gives the
homomorphism `γ ↦ (c γ, η γ)` from `Γ` to `H ⋊[β] Q`, which lifts `η`; conversely the first
coordinate of a homomorphism lifting `η` is a crossed cocycle. Gauge by `h : H` becomes conjugation
of the lift by `SemidirectProduct.inl h`.

When `Γ` is a group and `η` is its identity, the lifts are the splittings of the semidirect
product extension `H → H ⋊[α] Γ → Γ`, so crossed cocycles are the same as splittings, and gauge
orbits are the `H`-conjugacy classes of splittings. This is the underlying algebraic correspondence
by which a Langlands parameter `Γ →* H^∨ ⋊ Γ` projecting to the identity of `Γ` is a crossed
cocycle with values in the dual group `H^∨`.

## Main definitions

* `TauCeti.CrossedCocycle.toSemidirectHom`: the lift `γ ↦ (c γ, η γ)` of `η` to `H ⋊[β] Q`, and
  `TauCeti.CrossedCocycle.semidirectHomEquiv`, the equivalence it defines with the lifts of `η`.
* `TauCeti.CrossedCocycle.toSplitting`: the splitting `γ ↦ (c γ, γ)` of `H ⋊[α] Γ`, with inverse
  `GroupExtension.Splitting.toCrossedCocycle`, and `TauCeti.CrossedCocycle.splittingEquiv`, the
  equivalence they define.
* `TauCeti.CrossedCocycle.kerHom`: the restriction of a crossed cocycle for `β ∘ η` to the kernel of
  `η`, a homomorphism. It is equivariant for conjugation by `Γ`
  (`TauCeti.CrossedCocycle.kerHom_conjNormal_mul`).
* `TauCeti.CrossedCocycle.ofKer`: for a split surjection, the extension of an equivariant
  homomorphism from the kernel to the crossed cocycle that is trivial on the chosen section.
* `TauCeti.CrossedCocycle.instMulActionSemidirectLift`: conjugation on lifts by elements of `H`.

## Main results

* `TauCeti.CrossedCocycle.semidirectHomEquiv_smul` and
  `TauCeti.CrossedCocycle.semidirectHomEquiv_symm_smul`: equivariance in both directions.
* `TauCeti.CrossedCocycle.semidirectLift_smul_apply`: conjugation evaluated at a group element.
* `TauCeti.CrossedCocycle.toSemidirectHom_map` and `TauCeti.CrossedCocycle.toSplitting_map`: the
  lift and the splitting of a transformed cocycle.
* `TauCeti.CrossedCocycle.smul_eq_iff_of_closure_eq_top`: gauge equivalence can be checked on a
  set that generates the acting group.
* `TauCeti.CrossedCocycle.ext_of_closure_eq_top`: crossed cocycles are determined by their
  values on a generating set.
* `TauCeti.CrossedCocycle.forall_mem_normalClosure_iff`: for a set that acts trivially, a crossed
  cocycle is trivial on its normal closure if and only if it is trivial on the set.
* `TauCeti.CrossedCocycle.toSemidirectHom_smul` and `TauCeti.CrossedCocycle.toSplitting_smul`:
  gauge by `h` conjugates the lift by `SemidirectProduct.inl h`.
* `TauCeti.CrossedCocycle.stabilizer_eq_comap_centralizer_range`: the stabilizer of a crossed
  cocycle under gauge is the centralizer of its lift in `H`, where `H` is embedded in the semidirect
  product by `SemidirectProduct.inl`.
* `TauCeti.CrossedCocycle.isConj_toSplitting_iff`: two splittings are conjugate exactly when the
  crossed cocycles are gauge equivalent.
* `TauCeti.CrossedCocycle.eq_ofKer`: uniqueness of the extension that is trivial on the chosen
  section.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.1.
-/

public section

namespace TauCeti

open SemidirectProduct

namespace CrossedCocycle

variable {H : Type*} [Group H]

/-! ### Lifts of a prescribed projection -/

section SemidirectHom

variable {Γ Q : Type*} [Monoid Γ] [Group Q] {β : Q →* MulAut H} {η : Γ →* Q}

/-- The homomorphism `γ ↦ (c γ, η γ)` from `Γ` to `H ⋊[β] Q` attached to a crossed cocycle `c`
for `β ∘ η`; it lifts `η` (`TauCeti.CrossedCocycle.rightHom_comp_toSemidirectHom`). -/
def toSemidirectHom (c : CrossedCocycle (β.comp η)) : Γ →* H ⋊[β] Q where
  toFun γ := ⟨c γ, η γ⟩
  map_one' := by ext <;> simp
  map_mul' γ δ := by ext <;> simp [c.apply_mul]

theorem toSemidirectHom_apply (c : CrossedCocycle (β.comp η)) (γ : Γ) :
    c.toSemidirectHom γ = ⟨c γ, η γ⟩ :=
  (rfl)

@[simp]
theorem left_toSemidirectHom (c : CrossedCocycle (β.comp η)) (γ : Γ) :
    (c.toSemidirectHom γ).left = c γ :=
  (rfl)

@[simp]
theorem right_toSemidirectHom (c : CrossedCocycle (β.comp η)) (γ : Γ) :
    (c.toSemidirectHom γ).right = η γ :=
  (rfl)

/-- The homomorphism attached to a crossed cocycle lifts `η`. -/
@[simp]
theorem rightHom_comp_toSemidirectHom (c : CrossedCocycle (β.comp η)) :
    rightHom.comp c.toSemidirectHom = η :=
  MonoidHom.ext fun _ ↦ by simp

/-- Restricting a lift of `η` along `f` gives a lift of `η.comp f`. -/
@[simp]
theorem toSemidirectHom_comap (c : CrossedCocycle (β.comp η)) {Δ : Type*} [Monoid Δ]
    (f : Δ →* Γ) :
    toSemidirectHom (η := η.comp f) (c.comap f) = c.toSemidirectHom.comp f :=
  MonoidHom.ext fun δ ↦ by ext <;> simp

/-- The unit crossed cocycle lifts the projection by the canonical right inclusion. -/
@[simp]
theorem toSemidirectHom_one :
    (1 : CrossedCocycle (β.comp η)).toSemidirectHom = inr.comp η :=
  MonoidHom.ext fun γ ↦ by ext <;> simp

/-- The crossed cocycle for `β ∘ η` given by the first coordinate of a homomorphism
`s : Γ →* H ⋊[β] Q` lifting `η`. -/
def ofSemidirectHom (s : Γ →* H ⋊[β] Q) (hs : rightHom.comp s = η) :
    CrossedCocycle (β.comp η) where
  toFun γ := (s γ).left
  map_mul' γ δ := by
    rw [map_mul, mul_left, ← hs]
    simp

@[simp]
theorem ofSemidirectHom_apply (s : Γ →* H ⋊[β] Q) (hs : rightHom.comp s = η) (γ : Γ) :
    ofSemidirectHom s hs γ = (s γ).left :=
  (rfl)

/-- Crossed cocycles for `β ∘ η` are equivalent to the homomorphisms `Γ →* H ⋊[β] Q` lifting
`η`, by `c ↦ (γ ↦ (c γ, η γ))` with inverse the first coordinate. -/
def semidirectHomEquiv :
    CrossedCocycle (β.comp η) ≃ {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} where
  toFun c := ⟨c.toSemidirectHom, c.rightHom_comp_toSemidirectHom⟩
  invFun s := ofSemidirectHom s.val s.property
  left_inv c := ext fun _ ↦ by simp
  right_inv s := Subtype.ext <| MonoidHom.ext fun γ ↦ by
    ext
    · simp
    · simpa using (DFunLike.congr_fun s.property γ).symm

@[simp]
theorem coe_semidirectHomEquiv_apply (c : CrossedCocycle (β.comp η)) :
    (semidirectHomEquiv c : Γ →* H ⋊[β] Q) = c.toSemidirectHom :=
  (rfl)

@[simp]
theorem semidirectHomEquiv_symm_apply (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) :
    semidirectHomEquiv.symm s = ofSemidirectHom s.val s.property :=
  (rfl)

theorem toSemidirectHom_injective :
    Function.Injective (toSemidirectHom (β := β) (η := η)) :=
  fun _ _ h ↦ semidirectHomEquiv.injective (Subtype.ext h)

@[simp]
theorem toSemidirectHom_inj {c c' : CrossedCocycle (β.comp η)} :
    c.toSemidirectHom = c'.toSemidirectHom ↔ c = c' :=
  toSemidirectHom_injective.eq_iff

/-- Gauge by `h` conjugates the lift by `SemidirectProduct.inl h`. -/
theorem toSemidirectHom_smul (h : H) (c : CrossedCocycle (β.comp η)) (γ : Γ) :
    (h • c).toSemidirectHom γ = inl h * c.toSemidirectHom γ * (inl h)⁻¹ := by
  ext <;> simp [mul_assoc]

/-- The stabilizer of a crossed cocycle under gauge is the group of elements of `H` that commute
with all values of the lift. -/
theorem stabilizer_eq_comap_centralizer_range (c : CrossedCocycle (β.comp η)) :
    MulAction.stabilizer H c =
      (Subgroup.centralizer (Set.range c.toSemidirectHom)).comap (inl : H →* H ⋊[β] Q) := by
  ext h
  rw [MulAction.mem_stabilizer_iff, ← toSemidirectHom_inj, DFunLike.ext_iff, Subgroup.mem_comap,
    Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun γ ↦ by rw [toSemidirectHom_smul, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The lift construction commutes with equivariant change of coefficient groups. In particular,
this applies to a homomorphism of groups of points induced by a change of value algebra. -/
theorem toSemidirectHom_map {H' Q' : Type*} [Group H'] [Group Q'] {β' : Q' →* MulAut H'}
    (f : H →* H') (g : Q →* Q') (hf : ∀ q h, f (β q h) = β' (g q) (f h))
    (c : CrossedCocycle (β.comp η)) :
    (c.map (α' := β'.comp (g.comp η)) f (fun γ h ↦ hf (η γ) h)).toSemidirectHom =
      (SemidirectProduct.map f g
        (fun q ↦ MonoidHom.ext (hf q))).comp c.toSemidirectHom := by
  ext γ <;> simp

/-- Conjugation by `H` on homomorphisms lifting the fixed projection, transported from the
crossed-cocycle action. -/
instance instMulActionSemidirectLift :
    MulAction H {s : Γ →* H ⋊[β] Q // rightHom.comp s = η} :=
  (semidirectHomEquiv (β := β) (η := η)).symm.mulAction H

/-- The gauge action on crossed cocycles is equivariant for the action on lifts. -/
@[simp]
theorem semidirectHomEquiv_smul (h : H) (c : CrossedCocycle (β.comp η)) :
    semidirectHomEquiv (h • c) = h • semidirectHomEquiv c := by
  simp [Equiv.smul_def]

/-- The inverse correspondence intertwines conjugation on lifts and the gauge action. -/
-- Transport the action before semidirectHomEquiv_symm_apply expands the inverse.
@[simp↓]
theorem semidirectHomEquiv_symm_smul (h : H)
    (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) :
    semidirectHomEquiv.symm (h • s) = h • semidirectHomEquiv.symm s := by
  apply semidirectHomEquiv.injective
  rw [Equiv.apply_symm_apply, semidirectHomEquiv_smul, Equiv.apply_symm_apply]

/-- The action on a lift by a point of `H` is conjugation by its left inclusion. -/
@[simp]
theorem semidirectLift_smul_apply (h : H)
    (s : {s : Γ →* H ⋊[β] Q // rightHom.comp s = η}) (γ : Γ) :
    (h • s).val γ = inl h * s.val γ * (inl h)⁻¹ := by
  obtain ⟨c, rfl⟩ := semidirectHomEquiv.surjective s
  rw [← semidirectHomEquiv_smul]
  simpa only [coe_semidirectHomEquiv_apply] using toSemidirectHom_smul h c γ

end SemidirectHom

/-! ### Restriction to the kernel of the projection -/

section KerHom

variable {Γ Q : Type*} [Group Γ] [MulOneClass Q] {β : Q →* MulAut H} {η : Γ →* Q}

/-- The restriction of a crossed cocycle for an action through `η` to the kernel of `η`, which is a
homomorphism. -/
def kerHom (c : CrossedCocycle (β.comp η)) : η.ker →* H where
  toFun n := c n
  map_one' := c.apply_one
  map_mul' m n := by simp [c.apply_mul, MonoidHom.mem_ker.mp m.property]

@[simp]
theorem kerHom_apply (c : CrossedCocycle (β.comp η)) (n : η.ker) : c.kerHom n = c n :=
  (rfl)

/-- Gauge by `h` conjugates the restriction to the kernel by `h`. -/
theorem kerHom_smul_apply (h : H) (c : CrossedCocycle (β.comp η)) (n : η.ker) :
    (h • c).kerHom n = h * c.kerHom n * h⁻¹ := by
  simp [MonoidHom.mem_ker.mp n.property]

/-- **Equivariance of the restriction to the kernel.** The restriction `r` of a crossed cocycle `c`
satisfies `r(s n s⁻¹) c(s) = c(s) (β(η s) r(n))`. -/
theorem kerHom_conjNormal_mul (c : CrossedCocycle (β.comp η)) (s : Γ) (n : η.ker) :
    c.kerHom (MulAut.conjNormal s n) * c s = c s * β (η s) (c.kerHom n) := by
  have h := c.apply_mul (MulAut.conjNormal s n : η.ker) s
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp (MulAut.conjNormal s n).property, _root_.map_one,
    MulAut.one_apply, MulAut.conjNormal_apply, inv_mul_cancel_right, c.apply_mul s n] at h
  simpa using h.symm

end KerHom

/-- Two crossed cocycles are equal if they agree on a set that generates the acting group. -/
theorem ext_of_closure_eq_top {Γ : Type*} [Group Γ] {α : Γ →* MulAut H}
    {S : Set Γ} (hS : Subgroup.closure S = ⊤) {c c' : CrossedCocycle α}
    (h : ∀ s ∈ S, c s = c' s) : c = c' := by
  apply toSemidirectHom_injective (β := α) (η := MonoidHom.id Γ)
  apply MonoidHom.eq_of_eqOn_dense hS
  intro s hs
  apply SemidirectProduct.ext
  · simpa only [left_toSemidirectHom] using h s hs
  · simp only [right_toSemidirectHom]

/-- A gauge transformation carries the crossed cocycle `c` to `c'` if and only if it does so for
the values on a generating set. -/
theorem smul_eq_iff_of_closure_eq_top {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} {S : Set Γ}
    (hS : Subgroup.closure S = ⊤) (h : H) (c c' : CrossedCocycle α) :
    h • c = c' ↔ ∀ γ ∈ S, h * c γ * (α γ h)⁻¹ = c' γ :=
  ⟨fun hc γ _ ↦ by rw [← hc, smul_apply],
    fun hc ↦ ext_of_closure_eq_top hS fun γ hγ ↦ (smul_apply h c γ).trans (hc γ hγ)⟩

/-- **A crossed cocycle is trivial on a normal closure** if the generating set acts trivially and
the cocycle has the value `1` at each element of the generating set. -/
theorem forall_mem_normalClosure_iff {Γ : Type*} [Group Γ] {α : Γ →* MulAut H}
    (c : CrossedCocycle α) {s : Set Γ} (hs : ∀ r ∈ s, α r = 1) :
    (∀ γ ∈ Subgroup.normalClosure s, c γ = 1) ↔ ∀ r ∈ s, c r = 1 := by
  refine ⟨fun h r hr ↦ h r (Subgroup.subset_normalClosure hr), fun h γ hγ ↦ ?_⟩
  -- The set where `α` and `c` are trivial is the kernel of `γ ↦ (c γ, α γ)`, a normal subgroup.
  let f := c.toSemidirectHom (β := MonoidHom.id (MulAut H)) (η := α)
  have hf (δ : Γ) : (f δ).left = c δ := left_toSemidirectHom (β := MonoidHom.id _) c δ
  have hle : Subgroup.normalClosure s ≤ f.ker := Subgroup.normalClosure_le_normal fun r hr ↦
    MonoidHom.mem_ker.2 <| SemidirectProduct.ext ((hf r).trans (h r hr))
      ((right_toSemidirectHom (β := MonoidHom.id _) c r).trans (hs r hr))
  rw [← hf, MonoidHom.mem_ker.1 (hle hγ), SemidirectProduct.one_left]

/-! ### Splittings of the semidirect product -/

section Splitting

variable {Γ : Type*} [Group Γ] {α : Γ →* MulAut H}

/-- The splitting `γ ↦ (c γ, γ)` of the semidirect product extension `H → H ⋊[α] Γ → Γ`
attached to a crossed cocycle `c`: the lift `TauCeti.CrossedCocycle.toSemidirectHom` of the
identity of `Γ`. -/
def toSplitting (c : CrossedCocycle α) : (toGroupExtension α).Splitting where
  toMonoidHom := toSemidirectHom (β := α) (η := MonoidHom.id Γ) c
  rightInverse_rightHom _ := rfl

theorem toSplitting_apply (c : CrossedCocycle α) (γ : Γ) : c.toSplitting γ = ⟨c γ, γ⟩ :=
  (rfl)

@[simp]
theorem left_toSplitting (c : CrossedCocycle α) (γ : Γ) : (c.toSplitting γ).left = c γ :=
  (rfl)

/-- The unit crossed cocycle gives the canonical splitting `SemidirectProduct.inr`. -/
@[simp]
theorem toSplitting_one : (1 : CrossedCocycle α).toSplitting = inr_splitting α :=
  DFunLike.ext _ _ fun γ ↦ by ext <;> simp

/-- Gauge by `h` conjugates the splitting by `SemidirectProduct.inl h`. -/
theorem toSplitting_smul (h : H) (c : CrossedCocycle α) (γ : Γ) :
    (h • c).toSplitting γ = inl h * c.toSplitting γ * (inl h)⁻¹ :=
  toSemidirectHom_smul (β := α) (η := MonoidHom.id Γ) h c γ

/-- The splitting construction commutes with equivariant change of coefficient groups. -/
theorem toSplitting_map {H' : Type*} [Group H'] {α' : Γ →* MulAut H'} (f : H →* H')
    (hf : ∀ γ h, f (α γ h) = α' γ (f h)) (c : CrossedCocycle α) (γ : Γ) :
    (c.map f hf).toSplitting γ =
      SemidirectProduct.map f (.id Γ) (fun γ ↦ MonoidHom.ext (hf γ)) (c.toSplitting γ) := by
  ext <;> simp [toSplitting_apply]

end Splitting

end CrossedCocycle

end TauCeti

namespace GroupExtension.Splitting

open TauCeti SemidirectProduct

variable {H Γ : Type*} [Group H] [Group Γ] {α : Γ →* MulAut H}

/-- The crossed cocycle given by the first coordinate of a splitting of `H ⋊[α] Γ`, inverse to
`TauCeti.CrossedCocycle.toSplitting`. -/
def toCrossedCocycle (s : (toGroupExtension α).Splitting) : CrossedCocycle α :=
  CrossedCocycle.ofSemidirectHom (β := α) (η := MonoidHom.id Γ) s.toMonoidHom
    (MonoidHom.ext s.rightHom_splitting)

@[simp]
theorem toCrossedCocycle_apply (s : (toGroupExtension α).Splitting) (γ : Γ) :
    s.toCrossedCocycle γ = (s γ).left :=
  (rfl)

end GroupExtension.Splitting

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {H Γ : Type*} [Group H] [Group Γ] {α : Γ →* MulAut H}

@[simp]
theorem toCrossedCocycle_toSplitting (c : CrossedCocycle α) :
    c.toSplitting.toCrossedCocycle = c :=
  ext fun _ ↦ by simp

@[simp]
theorem toSplitting_toCrossedCocycle (s : (toGroupExtension α).Splitting) :
    s.toCrossedCocycle.toSplitting = s :=
  DFunLike.ext _ _ fun γ ↦ by ext <;> simp

/-- Crossed cocycles are equivalent to splittings of the semidirect product extension, by
`c ↦ (γ ↦ (c γ, γ))` with inverse the first coordinate. -/
def splittingEquiv : CrossedCocycle α ≃ (toGroupExtension α).Splitting where
  toFun := toSplitting
  invFun := GroupExtension.Splitting.toCrossedCocycle
  left_inv := toCrossedCocycle_toSplitting
  right_inv := toSplitting_toCrossedCocycle

@[simp]
theorem splittingEquiv_apply (c : CrossedCocycle α) : splittingEquiv c = c.toSplitting :=
  (rfl)

@[simp]
theorem splittingEquiv_symm_apply (s : (toGroupExtension α).Splitting) :
    splittingEquiv.symm s = s.toCrossedCocycle :=
  (rfl)

theorem toSplitting_injective : Function.Injective (toSplitting (α := α)) :=
  splittingEquiv.injective

@[simp]
theorem toSplitting_inj {c c' : CrossedCocycle α} : c.toSplitting = c'.toSplitting ↔ c = c' :=
  toSplitting_injective.eq_iff

/-- The splittings of two crossed cocycles are `H`-conjugate exactly when the crossed cocycles
are gauge equivalent. -/
theorem isConj_toSplitting_iff {c c' : CrossedCocycle α} :
    (toGroupExtension α).IsConj c.toSplitting c'.toSplitting ↔ ∃ h : H, h • c' = c := by
  simp only [GroupExtension.IsConj, toGroupExtension_inl, ← toSplitting_smul]
  refine exists_congr fun h ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact (toSplitting_injective (DFunLike.ext' hc)).symm
  · rw [← hc]

end TauCeti.CrossedCocycle

namespace TauCeti.CrossedCocycle

/-! ### Extension from the kernel of a split surjection -/

section OfKer

variable {Γ G A : Type*} [Group Γ] [MulOneClass G] [Group A] {χ : G →* MulAut A} {p : Γ →* G}
  {s : G →* Γ}

/-- Let `s` be a section of a homomorphism `p : Γ → G`. Let `G` act on a group `A`, and let `t` be a
homomorphism from the kernel of `p` to `A` that is equivariant for conjugation by the section. This
is the crossed cocycle `γ ↦ t (γ * (s (p γ))⁻¹)`, which agrees with `t` on the kernel and is trivial
on the section. -/
def ofKer (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ g (n : p.ker), t (MulAut.conjNormal (s g) n) = χ g (t n)) :
    CrossedCocycle (χ.comp p) where
  toFun γ := t ⟨γ * (s (p γ))⁻¹, p.mul_inv_section_mem_ker (DFunLike.congr_fun hs) γ⟩
  map_mul' γ δ := by
    rw [MonoidHom.comp_apply, ← ht, ← _root_.map_mul]
    congr 1
    ext
    simp [mul_assoc]

theorem ofKer_apply (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ g (n : p.ker), t (MulAut.conjNormal (s g) n) = χ g (t n))
    (γ : Γ) : ofKer hs t ht γ =
      t ⟨γ * (s (p γ))⁻¹, p.mul_inv_section_mem_ker (DFunLike.congr_fun hs) γ⟩ :=
  (rfl)

@[simp]
theorem ofKer_apply_coe (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ g (n : p.ker), t (MulAut.conjNormal (s g) n) = χ g (t n))
    (n : p.ker) : ofKer hs t ht n = t n := by
  have hn : p n = 1 := p.mem_ker.mp n.property
  simp [ofKer_apply, hn]

@[simp]
theorem ofKer_apply_section (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ g (n : p.ker), t (MulAut.conjNormal (s g) n) = χ g (t n))
    (g : G) : ofKer hs t ht (s g) = 1 := by
  have hg : p (s g) = g := DFunLike.congr_fun hs g
  rw [ofKer_apply]
  refine (congrArg t (Subtype.ext ?_)).trans (_root_.map_one t)
  simp [hg]

/-- A crossed cocycle that is trivial on the section is determined by its restriction to the
kernel. -/
theorem eq_ofKer (hs : p.comp s = MonoidHom.id G) (t : p.ker →* A)
    (ht : ∀ g (n : p.ker), t (MulAut.conjNormal (s g) n) = χ g (t n))
    (τ : CrossedCocycle (χ.comp p)) (hτ : ∀ n : p.ker, τ n = t n) (hτs : ∀ g, τ (s g) = 1) :
    τ = ofKer hs t ht := by
  ext γ
  have h := τ.apply_mul (γ * (s (p γ))⁻¹) (s (p γ))
  rw [inv_mul_cancel_right, hτs, _root_.map_one, mul_one] at h
  rw [ofKer_apply]
  exact h.trans (hτ ⟨_, p.mul_inv_section_mem_ker (DFunLike.congr_fun hs) γ⟩)

end OfKer

end TauCeti.CrossedCocycle
