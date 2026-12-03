/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Prod
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Twisted conjugation

A group endomorphism `F : G →* G` defines a left action on `G` by `y • δ = y * δ * (F y)⁻¹`.
This is the pullback of the commuting actions by left and right multiplication.

To give this action a canonical typeclass instance without conflicting with left multiplication on
`G`, we provide the type tag `MonoidHom.TwistedConj F` and its orbit quotient
`MonoidHom.TwistedConjClasses F`. When `F = MonoidHom.id G`, twisted conjugacy classes recover
ordinary conjugacy classes (`ConjClasses G`); when `G` is abelian, the action reduces to
multiplication by `g / F g`.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- The left twisted conjugation action `y • δ = y * δ * (F y)⁻¹`. Acting by `y⁻¹`
gives the convention `y⁻¹ * δ * F y` for twisted conjugacy. -/
@[instance_reducible] def twistedConjAction (F : G →* G) : MulAction G G :=
  letI := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  MulAction.compHom G ((MonoidHom.id G).prod ((MulEquiv.inv' G).toMonoidHom.comp F))

/-- The pointwise formula for twisted conjugation. Install the `SMul` field locally to use
`•` for this action rather than for the default action by multiplication. -/
@[simp] theorem twistedConjAction_smul (F : G →* G) (y δ : G) :
    letI := F.twistedConjAction.toSMul
    y • δ = y * δ * (F y)⁻¹ :=
  (mul_assoc _ _ _).symm

/-- Type tag for `G` equipped with the twisted conjugation action `g • b = g * b * (F g)⁻¹`
induced by an endomorphism `F : G →* G`. -/
@[ext]
structure TwistedConj (F : G →* G) where
  /-- The underlying element of the group. -/
  val : G

namespace TwistedConj

variable (F : G →* G)

instance : Inhabited F.TwistedConj := ⟨⟨1⟩⟩

/-- The canonical equivalence forgetting the twisted-conjugacy tag. -/
def equiv : F.TwistedConj ≃ G where
  toFun x := x.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : F.TwistedConj) : equiv F x = x.val := (rfl)

@[simp]
theorem equiv_symm_apply (b : G) : (equiv F).symm b = ⟨b⟩ := (rfl)

instance instMulAction : MulAction G F.TwistedConj where
  smul g x := ⟨@SMul.smul G G F.twistedConjAction.toSMul g x.val⟩
  one_smul x := TwistedConj.ext (F.twistedConjAction.one_smul x.val)
  mul_smul g h x := TwistedConj.ext (F.twistedConjAction.mul_smul g h x.val)

/-- The action on `F.TwistedConj` is twisted conjugation `g * x.val * (F g)⁻¹`. -/
@[simp]
theorem smul_val (g : G) (x : F.TwistedConj) : (g • x).val = g * x.val * (F g)⁻¹ :=
  F.twistedConjAction_smul g x.val

/-- Twisted conjugation on a representative element. -/
@[simp]
theorem smul_mk (g b : G) : g • (⟨b⟩ : F.TwistedConj) = ⟨g * b * (F g)⁻¹⟩ :=
  TwistedConj.ext (smul_val F g ⟨b⟩)

/-- In an abelian group, twisted conjugation by `g` multiplies by `g / F g`. -/
theorem smul_val_of_commGroup {A : Type*} [CommGroup A] (F : A →* A) (g : A)
    (x : F.TwistedConj) : (g • x).val = (g / F g) * x.val := by
  rw [smul_val, div_eq_mul_inv, mul_right_comm]

/-- Membership in the `F`-twisted stabilizer of `b` is `g * b * (F g)⁻¹ = b`. -/
theorem mem_stabilizer_iff (g b : G) :
    g ∈ MulAction.stabilizer G (⟨b⟩ : F.TwistedConj) ↔ g * b * (F g)⁻¹ = b := by
  rw [MulAction.mem_stabilizer_iff, TwistedConj.ext_iff, smul_val]

/-- Membership in the `F`-twisted stabilizer of `b`, rewritten as `g * b = b * F g`. -/
theorem mem_stabilizer_iff_mul (g b : G) :
    g ∈ MulAction.stabilizer G (⟨b⟩ : F.TwistedConj) ↔ g * b = b * F g := by
  rw [mem_stabilizer_iff, mul_inv_eq_iff_eq_mul]

/-- A representative is fixed by all of `G` under twisted conjugation exactly when every element
`g` satisfies `g * b * (F g)⁻¹ = b`. -/
theorem mem_fixedPoints_iff (b : G) :
    (⟨b⟩ : F.TwistedConj) ∈ MulAction.fixedPoints G F.TwistedConj ↔
      ∀ g : G, g * b * (F g)⁻¹ = b := by
  simp [_root_.MulAction.mem_fixedPoints, TwistedConj.ext_iff]

/-- Under the identity endomorphism, the identity element is fixed by the entire group. -/
theorem one_mem_fixedPoints_id (G : Type*) [Group G] :
    (⟨1⟩ : (MonoidHom.id G).TwistedConj) ∈ MulAction.fixedPoints G (MonoidHom.id G).TwistedConj :=
  (mem_fixedPoints_iff (MonoidHom.id G) 1).2 fun g ↦ by simp

section Map

variable {H : Type*} [Group H] {F₁ : G →* G} {F₂ : H →* H}

/-- A group homomorphism compatible with endomorphisms induces an equivariant map between the
corresponding twisted-conjugacy actions. -/
def map (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) :
    F₁.TwistedConj →ₑ[φ] F₂.TwistedConj where
  toFun x := ⟨φ x.val⟩
  map_smul' g x := by
    ext
    simp [hφ]

@[simp]
theorem map_val (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) (x : F₁.TwistedConj) :
    (map φ hφ x).val = φ x.val := (rfl)

@[simp]
theorem map_mk (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) (b : G) :
    map φ hφ ⟨b⟩ = ⟨φ b⟩ := (rfl)

end Map

end TwistedConj

/-- The quotient of `G` by `F`-twisted conjugation `c = g * b * (F g)⁻¹`. -/
abbrev TwistedConjClasses (F : G →* G) : Type _ :=
  MulAction.orbitRel.Quotient G F.TwistedConj

namespace TwistedConjClasses

section Basic

variable (F : G →* G)

/-- Send a group element to its `F`-twisted conjugacy class. -/
@[expose] def mk (b : G) : F.TwistedConjClasses :=
  Quotient.mk (MulAction.orbitRel G F.TwistedConj) ⟨b⟩

/-- Induction principle for `F.TwistedConjClasses`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : F.TwistedConjClasses → Prop} (h : ∀ b : G, motive (mk F b))
    (q : F.TwistedConjClasses) : motive q :=
  Quotient.inductionOn q fun x ↦ h x.val

/-- Every twisted conjugacy class has a representative in `G`. -/
theorem mk_surjective : Function.Surjective (mk F) := fun q ↦ by
  induction q with
  | h b => exact ⟨b, rfl⟩

/-- Two representatives have the same twisted conjugacy class precisely when a twisted
conjugator exists between them. -/
theorem mk_eq_mk_iff {b c : G} : mk F b = mk F c ↔ ∃ g : G, g * b * (F g)⁻¹ = c := by
  simpa [mk, TwistedConj.ext_iff] using
    (TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq (G := G)
      (x := (⟨b⟩ : F.TwistedConj)) (y := (⟨c⟩ : F.TwistedConj)))

/-- In an abelian group, two elements lie in the same `F`-twisted conjugacy class precisely when
they differ by multiplication by `g / F g`. -/
theorem mk_eq_mk_iff_of_commGroup {A : Type*} [CommGroup A] (F : A →* A) {b c : A} :
    mk F b = mk F c ↔ ∃ g : A, (g / F g) * b = c := by
  simp only [mk_eq_mk_iff, div_eq_mul_inv, mul_right_comm]

/-- A function invariant under `F`-twisted conjugation descends to `F.TwistedConjClasses`. -/
def lift {Y : Type*} (f : G → Y) (hf : ∀ g b : G, f (g * b * (F g)⁻¹) = f b) :
    F.TwistedConjClasses → Y :=
  TauCeti.MulAction.orbitRelQuotientLift (fun x : F.TwistedConj ↦ f x.val)
    fun g x ↦ by simpa using hf g x.val

@[simp]
theorem lift_mk {Y : Type*} (f : G → Y) (hf : ∀ g b : G, f (g * b * (F g)⁻¹) = f b)
    (b : G) : lift F f hf (mk F b) = f b := by
  rw [lift, mk, TauCeti.MulAction.orbitRelQuotientLift_mk]

/-- A map out of `F.TwistedConjClasses` is the descent of `f` precisely when its composite with
`mk F` equals `f`. -/
theorem eq_lift_iff {Y : Type*} {f : G → Y} {hf : ∀ g b : G, f (g * b * (F g)⁻¹) = f b}
    {ψ : F.TwistedConjClasses → Y} : ψ = lift F f hf ↔ ψ ∘ mk F = f := by
  refine ⟨fun h ↦ by subst h; ext b; simp, fun h ↦ ?_⟩
  ext q
  induction q with
  | h b => simpa using congrFun h b

end Basic

section Map

variable {H K : Type*} [Group H] [Group K]
  {F₁ : G →* G} {F₂ : H →* H} {F₃ : K →* K}

/-- A group homomorphism compatible with endomorphisms induces a map of twisted conjugacy
classes. -/
def map (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) :
    F₁.TwistedConjClasses → F₂.TwistedConjClasses :=
  MulActionHom.orbitRelQuotientMap (TwistedConj.map φ hφ)

@[simp]
theorem map_mk (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) (b : G) :
    map φ hφ (mk F₁ b) = mk F₂ (φ b) :=
  MulActionHom.orbitRelQuotientMap_mk (TwistedConj.map φ hφ) ⟨b⟩

@[simp]
theorem map_id (F : G →* G) :
    map (F₁ := F) (F₂ := F) (MonoidHom.id G) (fun _ ↦ rfl) = _root_.id := by
  ext q
  induction q with
  | h b => simp

/-- Composition of endomorphism-compatible homomorphisms induces the composite map on twisted
conjugacy classes. -/
theorem map_comp (ψ : H →* K) (hψ : ∀ h, ψ (F₂ h) = F₃ (ψ h))
    (φ : G →* H) (hφ : ∀ g, φ (F₁ g) = F₂ (φ g)) :
    map (ψ.comp φ) (fun g ↦ by simp [hφ, hψ]) = map ψ hψ ∘ map φ hφ := by
  ext q
  induction q with
  | h b => simp

/-- An endomorphism-compatible group isomorphism induces an equivalence of twisted conjugacy
classes. -/
def congr (e : G ≃* H) (he : ∀ g, e (F₁ g) = F₂ (e g)) :
    F₁.TwistedConjClasses ≃ F₂.TwistedConjClasses :=
  TauCeti.MulAction.orbitRelQuotientCongr e
    ((TwistedConj.equiv F₁).trans (e.toEquiv.trans (TwistedConj.equiv F₂).symm))
    fun g x ↦ TwistedConj.ext <| by simp [he]

@[simp]
theorem congr_mk (e : G ≃* H) (he : ∀ g, e (F₁ g) = F₂ (e g)) (b : G) :
    congr e he (mk F₁ b) = mk F₂ (e b) := by
  rw [congr, mk]
  exact TauCeti.MulAction.orbitRelQuotientCongr_mk _ _ _ (⟨b⟩ : F₁.TwistedConj)

@[simp]
theorem congr_symm_mk (e : G ≃* H) (he : ∀ g, e (F₁ g) = F₂ (e g)) (c : H) :
    (congr e he).symm (mk F₂ c) = mk F₁ (e.symm c) := by
  rw [congr, mk]
  exact TauCeti.MulAction.orbitRelQuotientCongr_symm_mk _ _ _ (⟨c⟩ : F₂.TwistedConj)

end Map

variable (G) in
/-- When the twisting endomorphism is the identity, twisted conjugacy classes are ordinary
conjugacy classes. -/
def idEquivConjClasses :
    (MonoidHom.id G).TwistedConjClasses ≃ ConjClasses G :=
  Quotient.congr (TwistedConj.equiv (MonoidHom.id G)) fun x y ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hg ↦ ?_⟩
    · have hv := congrArg TwistedConj.val hg
      simp only [TwistedConj.smul_val, MonoidHom.id_apply] at hv
      exact isConj_iff.2 ⟨g⁻¹, by simp [← hv, mul_assoc]⟩
    · obtain ⟨g, hg⟩ := isConj_iff.1 hg
      refine ⟨g⁻¹, TwistedConj.ext ?_⟩
      simp only [TwistedConj.equiv_apply] at hg
      simp only [TwistedConj.smul_val, MonoidHom.id_apply, inv_inv]
      simp [← hg, mul_assoc]

@[simp]
theorem idEquivConjClasses_mk (b : G) :
    idEquivConjClasses G (mk (MonoidHom.id G) b) = ConjClasses.mk b := (rfl)

@[simp]
theorem idEquivConjClasses_symm_mk (b : G) :
    (idEquivConjClasses G).symm (ConjClasses.mk b) = mk (MonoidHom.id G) b := (rfl)

/-- Under the identity endomorphism, two elements have the same twisted conjugacy class
precisely when they are conjugate. -/
theorem mk_id_eq_mk_iff {b c : G} :
    mk (MonoidHom.id G) b = mk (MonoidHom.id G) c ↔ IsConj b c := by
  rw [← (idEquivConjClasses G).apply_eq_iff_eq, idEquivConjClasses_mk, idEquivConjClasses_mk,
    ConjClasses.mk_eq_mk_iff_isConj]

end TwistedConjClasses

end MonoidHom
