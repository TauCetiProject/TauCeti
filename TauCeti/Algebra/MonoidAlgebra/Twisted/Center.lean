/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-!
# Centers of twisted monoid algebras

Commutation with the basis elements tests centrality for every twisted monoid algebra.
For a commutative cancellative monoid, centrality says that each coefficient multiplied by either
opposite factor-set value gives the same result. The factors themselves may differ when the scalar
coefficient cannot be cancelled. With cancellation away from zero, the center is the span
of the basis elements at which the factor set is symmetric against every monoid element.

For a commutative index monoid, `centralIndices` is the submonoid of central basis indices and
`centerOf` bundles its basis elements into the center. The injective map `centerHom` from the
restricted twisted algebra has image exactly the central elements supported on this submonoid,
with no cancellation needed. When the index monoid is cancellative and nonzero scalar
coefficients cancel, `centerEquiv` identifies the restricted algebra with the whole center.

A monoid homomorphism `p : H →* G` whose image has trivial mixed twists maps
`MonoidAlgebra R H` into the center via `centralMonoidAlgHom` (injectively when `p` is
injective, `centralMonoidAlgHom_injective`), and when `H` is commutative equips
`twistedMonoidAlgebra R G α` with the `MonoidAlgebra R H`-algebra structure
`centralMonoidAlgebra`.
-/

public section

namespace TauCeti.TwistedMonoidAlgebra

section Monoid

variable {R G : Type*} [CommSemiring R] [Monoid G]
  {α : G → G → Rˣ} [IsFactorSet α]

/-- A twisted monoid-algebra element is central exactly when it commutes with every
basis element. -/
theorem mem_center_iff_commute_of (f : twistedMonoidAlgebra R G α) :
    f ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) ↔ ∀ b, Commute f (of b) := by
  -- The algebra is associative, so the basis test's additional associativity conditions vanish.
  rw [Subalgebra.mem_center_iff, ← Semigroup.mem_center_iff]
  simpa only [mul_assoc, eq_self, implies_true, forall_const, and_true,
    Commute.symm_iff, basis_apply] using
    ((basis R G α).mem_center_iff (z := f))

end Monoid

section CommMonoidCoefficients

variable {R H : Type*} [CommSemiring R] [CommMonoid H]
  {β : H → H → Rˣ} [IsFactorSet β]

/-- Opposite weighted coefficients suffice for commutation, without index cancellation. -/
theorem commute_of_coeff (f : twistedMonoidAlgebra R H β) (b : H)
    (h : ∀ a, (basis R H β).repr f a * (β a b : R) =
      (basis R H β).repr f a * (β b a : R)) : Commute f (of b) := by
  rw [commute_iff_eq]
  apply (basis R H β).repr.injective
  rw [repr_mul_of, repr_of_mul]
  apply Finsupp.sum_congr
  intro a _
  rw [mul_comm b a, h a]

/-- If right translation by the tested index is injective on the coefficient support,
commutation is equality of the opposite factor-set-weighted coefficients. -/
theorem commute_of_iff_of_injOn (f : twistedMonoidAlgebra R H β) (b : H)
    (hb : Set.InjOn (fun a : H ↦ a * b) ↑((basis R H β).repr f).support) :
    Commute f (of b) ↔ ∀ a,
      (basis R H β).repr f a * (β a b : R) =
        (basis R H β).repr f a * (β b a : R) := by
  classical
  rw [commute_iff_eq]
  constructor
  · intro h a
    by_cases ha : a ∈ ((basis R H β).repr f).support
    · have he := congrArg (fun z ↦ (basis R H β).repr z (a * b)) h
      rw [repr_mul_of_apply_of_unique f a b (fun x hx he ↦ hb hx ha he),
        mul_comm a b, repr_of_mul_apply_of_unique f a b (fun x hx he ↦
          hb hx ha (by simpa only [mul_comm b] using he))] at he
      exact he
    · simp [Finsupp.notMem_support_iff.mp ha]
  · exact commute_of_coeff f b

/-- A right regular tested index gives the coefficientwise commutation criterion. -/
theorem commute_of_iff_of_isRightRegular (f : twistedMonoidAlgebra R H β) (b : H)
    (hb : IsRightRegular b) :
    Commute f (of b) ↔ ∀ a,
      (basis R H β).repr f a * (β a b : R) =
        (basis R H β).repr f a * (β b a : R) :=
  commute_of_iff_of_injOn f b fun _ _ _ _ he ↦ hb he


/-- Coefficientwise commutation with a basis element over a cancellative commutative monoid. -/
theorem commute_of_iff [IsRightCancelMul H] (f : twistedMonoidAlgebra R H β) (b : H) :
    Commute f (of b) ↔ ∀ a,
      (basis R H β).repr f a * (β a b : R) =
        (basis R H β).repr f a * (β b a : R) :=
  commute_of_iff_of_isRightRegular f b fun _ _ h ↦ mul_right_cancel h

end CommMonoidCoefficients

section CommMonoid

variable {R G : Type*} [CommSemiring R] [CommMonoid G]
  {α : G → G → Rˣ} [IsFactorSet α]

/-- A basis element is central exactly when the factor set is symmetric against every
index, without requiring index cancellation or scalar cancellation. -/
@[simp]
theorem of_mem_center_iff (a : G) :
    of a ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) ↔ ∀ b, α a b = α b a := by
  rw [mem_center_iff_commute_of]
  constructor
  · intro h b
    have he := (h b).eq
    rw [of_mul_of, of_mul_of, mul_comm b a] at he
    apply Units.ext
    simpa only [map_smul, repr_of, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using congrArg (fun z ↦ (basis R G α).repr z (a * b)) he
  · intro h b
    rw [commute_iff_eq, of_mul_of, of_mul_of, h b, mul_comm a b]

/-- Opposite weighted coefficients suffice for centrality without index cancellation. -/
theorem mem_center_of_coeff (f : twistedMonoidAlgebra R G α)
    (h : ∀ a b, (basis R G α).repr f a * (α a b : R) =
      (basis R G α).repr f a * (α b a : R)) :
    f ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  (mem_center_iff_commute_of f).mpr fun b ↦ commute_of_coeff f b fun a ↦ h a b

/-- Support on symmetric factor-set indices suffices for centrality without cancellation. -/
theorem mem_center_of_support (f : twistedMonoidAlgebra R G α)
    (h : ∀ a ∈ ((basis R G α).repr f).support, ∀ b, α a b = α b a) :
    f ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) := by
  apply mem_center_of_coeff
  intro a b
  by_cases ha : a ∈ ((basis R G α).repr f).support
  · rw [h a ha b]
  · simp [Finsupp.notMem_support_iff.mp ha]

/-- The submonoid of indices whose normalized basis elements are central. -/
def centralIndices (α : G → G → Rˣ) [IsFactorSet α] : Submonoid G where
  carrier := {a | ∀ b, α a b = α b a}
  one_mem' := by simp [IsFactorSet.one_left, IsFactorSet.one_right]
  mul_mem' := by
    intro a b ha hb
    apply (of_mem_center_iff (α := α) (a * b)).mp
    have hc := (Subalgebra.center R (twistedMonoidAlgebra R G α)).mul_mem
      ((of_mem_center_iff a).mpr ha) ((of_mem_center_iff b).mpr hb)
    rw [of_mul_of] at hc
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using
      (Subalgebra.center R (twistedMonoidAlgebra R G α)).smul_mem hc (↑(α a b)⁻¹ : R)

/-- Central-index membership is symmetry of the factor set. -/
@[simp]
theorem mem_centralIndices (a : G) : a ∈ centralIndices α ↔ ∀ b, α a b = α b a := Iff.rfl

/-- The central-index twist restricts the original factor set along the inclusion. -/
instance : IsFactorSet (fun a b : centralIndices α ↦ α a b) :=
  IsFactorSet.comp (centralIndices α).subtype α

/-- A normalized basis element at a central index, bundled as an element of the center. -/
noncomputable def centerOf (a : centralIndices α) :
    Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  ⟨of (a : G), (of_mem_center_iff _).mpr ((mem_centralIndices _).mp a.property)⟩

/-- The bundled central basis element has the expected ambient value. -/
@[simp]
theorem coe_centerOf (a : centralIndices α) :
    (centerOf a : twistedMonoidAlgebra R G α) = of (a : G) := (rfl)

/-- The restricted twisted algebra embeds canonically in the center, preserving its twist. -/
noncomputable def centerHom (α : G → G → Rˣ) [IsFactorSet α] :
    twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b) →ₐ[R]
      Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  lift (fun a ↦ centerOf a)
    (by apply Subtype.ext; simp)
    (by intro a b; apply Subtype.ext; simp only [coe_centerOf, of_mul_of, Subalgebra.coe_mul,
      Subalgebra.coe_smul, Submonoid.coe_mul])

/-- The restricted center map sends normalized basis elements to bundled central elements. -/
@[simp]
theorem centerHom_of (a : centralIndices α) :
    centerHom α (of a) =
      centerOf a := by
  simp only [centerHom, lift_of]

/-- In ambient basis coordinates, the restricted center map extends coefficients by zero. -/
theorem repr_centerHom (f : twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b)) :
    (basis R G α).repr ((centerHom α f :
      Subalgebra.center R (twistedMonoidAlgebra R G α)) : twistedMonoidAlgebra R G α) =
        Finsupp.mapDomain (fun a : centralIndices α ↦ (a : G))
          ((basis R (centralIndices α) (fun a b ↦ α a b)).repr f) := by
  let b := basis R (centralIndices α) (fun a b ↦ α a b)
  have h : (basis R G α).repr.toLinearMap ∘ₗ
      ((Subalgebra.center R (twistedMonoidAlgebra R G α)).val.toLinearMap ∘ₗ
        (centerHom α).toLinearMap) =
      Finsupp.lmapDomain R R (fun a : centralIndices α ↦ (a : G)) ∘ₗ b.repr.toLinearMap := by
    apply b.ext
    intro a
    simp [b, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun h f

/-- The restricted center map leaves every included coefficient unchanged. -/
@[simp]
theorem repr_centerHom_apply (f : twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b))
    (a : centralIndices α) :
    (basis R G α).repr ((centerHom α f :
      Subalgebra.center R (twistedMonoidAlgebra R G α)) : twistedMonoidAlgebra R G α) (a : G) =
      (basis R (centralIndices α) (fun a b ↦ α a b)).repr f a := by
  rw [repr_centerHom, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

/-- Coefficients of the restricted center map vanish outside the included indices. -/
theorem repr_centerHom_apply_eq_zero
    (f : twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b))
    (a : G) (ha : a ∉ centralIndices α) :
    (basis R G α).repr ((centerHom α f :
      Subalgebra.center R (twistedMonoidAlgebra R G α)) : twistedMonoidAlgebra R G α) a = 0 := by
  rw [repr_centerHom]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨x, rfl⟩
  exact ha x.property

/-- The restricted center map is injective even without scalar cancellation. -/
theorem centerHom_injective : Function.Injective (centerHom α) := by
  intro f g h
  apply (basis R (centralIndices α) _).repr.injective
  apply Finsupp.mapDomain_injective Subtype.val_injective
  have he := congrArg (fun x : Subalgebra.center R (twistedMonoidAlgebra R G α) ↦
    (basis R G α).repr (x : twistedMonoidAlgebra R G α)) h
  simpa only [repr_centerHom] using he

/-- A bundled central element is in the restricted map's image exactly when its coefficients
are supported on the central-index submonoid, without any cancellation assumption. -/
theorem mem_range_centerHom_iff (f : Subalgebra.center R (twistedMonoidAlgebra R G α)) :
    f ∈ Set.range (centerHom α) ↔
      ∀ a ∈ ((basis R G α).repr (f : twistedMonoidAlgebra R G α)).support,
        a ∈ centralIndices α := by
  constructor
  · rintro ⟨g, rfl⟩ a ha
    by_contra hn
    exact (Finsupp.mem_support_iff.mp ha) (repr_centerHom_apply_eq_zero g a hn)
  · intro hs
    have hm : (basis R G α).repr f.val ∈ Set.range
        (Finsupp.mapDomain (fun a : centralIndices α ↦ (a : G))) := by
      apply (Finsupp.mem_range_mapDomain_iff _ Subtype.val_injective _).mpr
      intro a ha
      by_contra hn
      exact ha ⟨⟨a, hs a (Finsupp.mem_support_iff.mpr hn)⟩, rfl⟩
    obtain ⟨v, hv⟩ := hm
    refine ⟨(basis R (centralIndices α) _).repr.symm v, Subtype.ext ?_⟩
    apply (basis R G α).repr.injective
    rw [repr_centerHom, LinearEquiv.apply_symm_apply, hv]

/-- The algebra map into the center induced by `p`, sending ordinary monomials to normalized
monomials when both mixed twists are trivial. -/
noncomputable def centralMonoidAlgHom {H : Type*} [Monoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    MonoidAlgebra R H →ₐ[R] Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  MonoidAlgebra.lift R _ H
    { toFun := fun a ↦ ⟨of (p a), (of_mem_center_iff _).2 fun b ↦ (hl a b).trans (hr a b).symm⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [of_mul_of, hl a (p b)]) }

/-- In the ambient algebra, the central monoid-algebra map sends a singleton to the
corresponding scalar multiple of the normalized monomial. -/
@[simp]
theorem coe_centralMonoidAlgHom_single {H : Type*} [Monoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (a : H) (r : R) :
    (centralMonoidAlgHom p hl hr (MonoidAlgebra.single a r) : twistedMonoidAlgebra R G α) =
      r • of (p a) := by
  simp [centralMonoidAlgHom, MonoidAlgebra.lift_single]

/-- In ambient basis coordinates, the central monoid-algebra map pushes coefficients forward
along the monoid homomorphism. -/
theorem repr_centralMonoidAlgHom {H : Type*} [Monoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (x : MonoidAlgebra R H) :
    (basis R G α).repr (centralMonoidAlgHom p hl hr x : twistedMonoidAlgebra R G α) =
      Finsupp.mapDomain p x.coeff := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finsupp.mapDomain_add]
  | single a r =>
    simp [coe_centralMonoidAlgHom_single, Finsupp.mapDomain_single, Finsupp.smul_single]

/-- The central monoid-algebra map is injective whenever the exponent map is injective. -/
theorem centralMonoidAlgHom_injective {H : Type*} [Monoid H] (p : H →* G)
    (hp : Function.Injective p) (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    Function.Injective (centralMonoidAlgHom p hl hr) := by
  intro a b hab
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injective hp
  have he := congrArg (fun x : Subalgebra.center R (twistedMonoidAlgebra R G α) ↦
    (basis R G α).repr (x : twistedMonoidAlgebra R G α)) hab
  simpa only [repr_centralMonoidAlgHom] using he

/-- A bundled central element lies in the image of `centralMonoidAlgHom` exactly when its
ambient coefficients vanish outside `Set.range p`. -/
theorem mem_range_centralMonoidAlgHom_iff {H : Type*} [Monoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1)
    (f : Subalgebra.center R (twistedMonoidAlgebra R G α)) :
    f ∈ Set.range (centralMonoidAlgHom p hl hr) ↔
      ∀ g ∉ Set.range p, (basis R G α).repr (f : twistedMonoidAlgebra R G α) g = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ g hg
    rw [repr_centralMonoidAlgHom]
    exact Finsupp.mapDomain_of_notMem_range x.coeff g hg
  · intro hf
    refine ⟨((basis R G α).repr (f : twistedMonoidAlgebra R G α)).sum fun g r ↦
      if h : g ∈ Set.range p then MonoidAlgebra.single h.choose r else 0, Subtype.ext ?_⟩
    change ((Subalgebra.center R (twistedMonoidAlgebra R G α)).val.comp
      (centralMonoidAlgHom p hl hr)) _ = _
    rw [Finsupp.sum, map_sum]
    conv_rhs =>
      rw [← (basis R G α).linearCombination_repr (f : twistedMonoidAlgebra R G α),
        Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hmem : g ∈ Set.range p := by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hg (hf g hnot)
    simp only [hmem, ↓reduceDIte, AlgHom.comp_apply, Subalgebra.val_apply,
      coe_centralMonoidAlgHom_single, hmem.choose_spec, basis_apply]

/-- The central algebra map induced by `p` equips the twisted algebra with an algebra structure
over `MonoidAlgebra R H`. -/
@[instance_reducible]
noncomputable def centralMonoidAlgebra {H : Type*} [CommMonoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    Algebra (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) :=
  let f := centralMonoidAlgHom p hl hr
  ((Subalgebra.center R _).val.comp f).toRingHom.toAlgebra' fun a b ↦
    ((Subalgebra.mem_center_iff.mp (f a).property) b).symm

/-- The scalar map is the ambient value of the central algebra map induced by `p`. -/
theorem algebraMap_centralMonoidAlgebra {H : Type*} [CommMonoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (x : MonoidAlgebra R H) :
    letI := centralMonoidAlgebra p hl hr
    algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) x =
      (centralMonoidAlgHom p hl hr x).val :=
  (rfl)

/-- The central scalar map sends a single coefficient to that coefficient times the
corresponding normalized monomial. -/
@[simp]
theorem algebraMap_centralMonoidAlgebra_single {H : Type*} [CommMonoid H] (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (a : H) (r : R) :
    letI := centralMonoidAlgebra p hl hr
    algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) (MonoidAlgebra.single a r) =
      r • of (p a) :=
  coe_centralMonoidAlgHom_single p hl hr a r

/-- The central scalar map is injective whenever the exponent map `p` is injective. -/
theorem algebraMap_centralMonoidAlgebra_injective {H : Type*} [CommMonoid H] (p : H →* G)
    (hp : Function.Injective p) (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralMonoidAlgebra p hl hr
    Function.Injective (algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α)) :=
  fun _ _ hab ↦ centralMonoidAlgHom_injective p hp hl hr (Subtype.ext hab)

end CommMonoid

section CancelCommMonoid

variable {R G : Type*} [CommSemiring R] [CommMonoid G] [IsRightCancelMul G]
  {α : G → G → Rˣ} [IsFactorSet α]

/-- Centrality means that every coefficient multiplied by either opposite factor-set value
gives the same result. The two factor-set values need not themselves be equal. -/
theorem mem_center_iff_coeff (f : twistedMonoidAlgebra R G α) :
    f ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) ↔ ∀ a b,
      (basis R G α).repr f a * (α a b : R) =
        (basis R G α).repr f a * (α b a : R) := by
  rw [mem_center_iff_commute_of]
  simp_rw [commute_of_iff]
  exact forall_comm

/-- If nonzero scalar coefficients can be cancelled, centrality is support on exponents
where the factor set is symmetric against every test element. -/
theorem mem_center_iff_support [IsLeftCancelMulZero R] (f : twistedMonoidAlgebra R G α) :
    f ∈ Subalgebra.center R (twistedMonoidAlgebra R G α) ↔
      ∀ a ∈ ((basis R G α).repr f).support, ∀ b, α a b = α b a := by
  rw [mem_center_iff_coeff]
  simp_rw [mul_eq_mul_left_iff, Units.val_inj, or_iff_not_imp_right,
    Finsupp.mem_support_iff]
  exact forall_congr' fun a ↦ forall_comm

/-- The center is the span of the symmetric-factor-set basis elements when nonzero
scalar coefficients can be cancelled. -/
theorem center_toSubmodule_eq_span [IsLeftCancelMulZero R] :
    (Subalgebra.center R (twistedMonoidAlgebra R G α)).toSubmodule =
      Submodule.span R (of '' {a : G | ∀ b, α a b = α b a}) := by
  have hb : (basis R G α : G → twistedMonoidAlgebra R G α) = of :=
    funext fun a ↦ basis_apply R G α a
  have hi : (basis R G α) '' {a : G | ∀ b, α a b = α b a} =
      of '' {a : G | ∀ b, α a b = α b a} := congrArg (fun v ↦ v '' _) hb
  rw [← hi]
  ext f
  rw [Subalgebra.mem_toSubmodule, mem_center_iff_support, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

/-- Under index and nonzero-scalar cancellation, the restricted map exhausts the center. -/
theorem centerHom_surjective [IsLeftCancelMulZero R] : Function.Surjective (centerHom α) := by
  intro f
  exact (mem_range_centerHom_iff f).mpr fun a ha ↦
    (mem_centralIndices a).mpr ((mem_center_iff_support f.val).mp f.property a ha)

/-- The center is the twisted algebra restricted to its central-index submonoid. -/
noncomputable def centerEquiv [IsLeftCancelMulZero R] :
    twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b) ≃ₐ[R]
      Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  AlgEquiv.ofBijective (centerHom α) ⟨centerHom_injective, centerHom_surjective⟩

/-- Direct applications of the restricted center equivalence are the canonical inclusion. -/
@[simp]
theorem centerEquiv_apply [IsLeftCancelMulZero R]
    (f : twistedMonoidAlgebra R (centralIndices α) (fun a b ↦ α a b)) :
    centerEquiv (α := α) f = centerHom α f :=
  AlgEquiv.ofBijective_apply _ _ _

/-- The forward map of the restricted center equivalence is the canonical inclusion. -/
@[simp]
theorem centerEquiv_toAlgHom [IsLeftCancelMulZero R] :
    (centerEquiv (α := α)).toAlgHom = centerHom α :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- Inverse center coordinates are the ambient coefficients at the included central indices. -/
@[simp]
theorem repr_centerEquiv_symm_apply [IsLeftCancelMulZero R]
    (f : Subalgebra.center R (twistedMonoidAlgebra R G α)) (a : centralIndices α) :
    (basis R (centralIndices α) (fun a b ↦ α a b)).repr (centerEquiv.symm f) a =
      (basis R G α).repr (f : twistedMonoidAlgebra R G α) (a : G) := by
  simpa only [← centerEquiv_toAlgHom, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply] using
    (repr_centerHom_apply (centerEquiv.symm f) a).symm

/-- The inverse restricted center equivalence recovers the basis element at a central index. -/
@[simp]
theorem centerEquiv_symm_of [IsLeftCancelMulZero R] (a : centralIndices α) :
    (centerEquiv (α := α)).symm
      (centerOf a) = of a :=
  by
    apply (centerEquiv (α := α)).symm_apply_eq.mpr
    simp

end CancelCommMonoid

end TauCeti.TwistedMonoidAlgebra
