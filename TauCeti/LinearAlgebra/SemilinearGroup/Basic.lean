/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The semilinear group

Following P. J. Cameron, *Notes on classical groups*, §1.3, we realize `ΓL(V)` inside
the additive automorphisms of `V`. This lets us compare linear groups for different
scalar structures on the same additive group.

For nonzero spaces, `TauCeti.semilinearGroup.companion` records the automorphism of
the scalars. Its kernel is the linear group, and a basis splits the homomorphism
by applying a scalar automorphism to each coordinate.
-/

public section

namespace TauCeti

variable (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V]

/-- The subgroup of additive automorphisms semilinear for some automorphism of `K`. -/
def semilinearGroup : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {f | ∃ σ : RingAut K, ∀ (c : K) (v : V), f (c • v) = σ c • f v}
  one_mem' := ⟨1, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨σ, hσ⟩ ⟨τ, hτ⟩
    exact ⟨σ * τ, fun c v ↦ by simp [hτ, hσ]⟩
  inv_mem' := by
    rintro f ⟨σ, hσ⟩
    refine ⟨σ.symm, fun c v ↦ f.injective ?_⟩
    simp [hσ]

/-- Membership in `ΓL(V)` is the existence of a companion automorphism. -/
theorem mem_semilinearGroup_iff {f : V ≃ₗ[ℤ] V} :
    f ∈ semilinearGroup K V ↔ ∃ σ : RingAut K, ∀ (c : K) (v : V), f (c • v) = σ c • f v :=
  Iff.rfl

/-- Forget the scalar structure of a linear automorphism. -/
def linearToInt : (V ≃ₗ[K] V) →* (V ≃ₗ[ℤ] V) where
  toFun := LinearEquiv.restrictScalars ℤ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restricting scalars leaves the underlying function unchanged. -/
@[simp] theorem linearToInt_apply (f : V ≃ₗ[K] V) (v : V) :
    linearToInt K V f v = f v := (rfl)

/-- Forgetting the scalar structure preserves distinct automorphisms. -/
theorem linearToInt_injective : Function.Injective (linearToInt K V) :=
  LinearEquiv.restrictScalars_injective ℤ

/-- An additive automorphism is linear precisely when it preserves scalar multiplication. -/
theorem mem_range_linearToInt_iff {f : V ≃ₗ[ℤ] V} :
    f ∈ (linearToInt K V).range ↔ ∀ (c : K) (v : V), f (c • v) = c • f v := by
  constructor
  · rintro ⟨g, rfl⟩ c v
    simp
  · intro h
    exact ⟨{ f.toAddEquiv with map_smul' := h }, rfl⟩

/-- Linear automorphisms belong to the semilinear group. -/
theorem range_linearToInt_le_semilinearGroup :
    (linearToInt K V).range ≤ semilinearGroup K V :=
  fun _ hf ↦ ⟨1, (mem_range_linearToInt_iff K V).mp hf⟩

namespace semilinearGroup

variable {K V} [Nontrivial V]

/-- A semilinear automorphism of a nonzero space determines its companion uniquely. -/
theorem companion_unique (f : semilinearGroup K V) {σ τ : RingAut K}
    (hσ : ∀ (c : K) (v : V), f.val (c • v) = σ c • f.val v)
    (hτ : ∀ (c : K) (v : V), f.val (c • v) = τ c • f.val v) : σ = τ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  ext c
  exact smul_left_injective K (f.val.map_ne_zero_iff.mpr hv)
    ((hσ c v).symm.trans (hτ c v))

variable (K V) in
/-- The homomorphism sending a semilinear automorphism to its companion. -/
noncomputable def companion : semilinearGroup K V →* RingAut K where
  toFun f := Classical.choose f.property
  map_one' := companion_unique 1 (Classical.choose_spec (1 : semilinearGroup K V).property)
    (fun _ _ ↦ rfl)
  map_mul' f g := by
    apply companion_unique (f * g) (Classical.choose_spec (f * g).property)
    intro c v
    exact (congrArg f.val (Classical.choose_spec g.property c v)).trans
      (Classical.choose_spec f.property _ _)

/-- The companion describes how a semilinear map acts on scalar multiples. -/
@[simp] theorem apply_smul_eq_companion_smul (f : semilinearGroup K V) (c : K) (v : V) :
    f.val (c • v) = companion K V f c • f.val v :=
  Classical.choose_spec f.property c v

/-- An automorphism of `K` is the companion of `f` if and only if it governs how `f` acts on
scalar multiples. -/
theorem companion_eq_iff {f : semilinearGroup K V} {σ : RingAut K} :
    companion K V f = σ ↔ ∀ (c : K) (v : V), f.val (c • v) = σ c • f.val v :=
  ⟨fun h c v ↦ by rw [← h, apply_smul_eq_companion_smul],
    companion_unique f (apply_smul_eq_companion_smul f)⟩

variable (K V)

/-- The linear subgroup is exactly the kernel of the companion homomorphism. -/
theorem ker_companion :
    (companion K V).ker = (linearToInt K V).range.subgroupOf (semilinearGroup K V) := by
  ext f
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_range_linearToInt_iff, companion_eq_iff]
  simp only [RingAut.one_apply]

omit [Nontrivial V] in
/-- The linear group is normal in the semilinear group, including in dimension zero. -/
instance normal_range_linearToInt :
    ((linearToInt K V).range.subgroupOf (semilinearGroup K V)).Normal := by
  cases subsingleton_or_nontrivial V
  · exact ⟨fun x h y ↦ by rwa [Subsingleton.elim (y * x * y⁻¹) x]⟩
  · rw [← ker_companion]
    infer_instance

variable {K V} {ι : Type*}

omit [Nontrivial V] in
/-- Apply an automorphism of the scalars to the coordinates in the basis `b`. -/
noncomputable def _root_.Module.Basis.semilinearSection (b : Module.Basis ι K V) :
    RingAut K →* semilinearGroup K V :=
  MonoidHom.mk' (fun σ ↦ ⟨((b.repr.toAddEquiv.trans (Finsupp.mapRange.addEquiv σ.toAddEquiv)).trans
    b.repr.symm.toAddEquiv).toIntLinearEquiv, σ, by
      intro c v
      apply b.repr.injective
      ext i
      simp⟩) (by
    intro σ τ
    apply Subtype.ext
    ext v
    apply b.repr.injective
    ext i
    simp)

omit [Nontrivial V] in
/-- Coordinates of a vector transformed by the section associated to `b`. -/
@[simp] theorem _root_.Module.Basis.repr_semilinearSection
    (b : Module.Basis ι K V) (σ : RingAut K) (v : V) (i : ι) :
    b.repr ((b.semilinearSection σ).val v) i = σ (b.repr v i) := by
  simp [Module.Basis.semilinearSection]

omit [Nontrivial V] in
/-- In the standard basis the section acts by postcomposition. -/
@[simp] theorem _root_.Module.Basis.semilinearSection_basisFun_apply [Finite ι]
    (σ : RingAut K) (v : ι → K) (i : ι) :
    ((Pi.basisFun K ι).semilinearSection σ).val v i = σ (v i) := by
  simpa only [Pi.basisFun_repr] using (Pi.basisFun K ι).repr_semilinearSection σ v i

/-- Every basis gives a section of the companion homomorphism. -/
@[simp] theorem _root_.Module.Basis.companion_semilinearSection
    (b : Module.Basis ι K V) (σ : RingAut K) :
    companion K V (b.semilinearSection σ) = σ := by
  rw [companion_eq_iff]
  intro c v
  apply b.repr.injective
  ext i
  simp only [Module.Basis.repr_semilinearSection, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, map_mul]

/-- Every scalar automorphism occurs as a companion. -/
theorem companion_surjective : Function.Surjective (companion K V) :=
  fun σ ↦ ⟨_, (Module.Free.chooseBasis K V).companion_semilinearSection σ⟩

end semilinearGroup

end TauCeti
