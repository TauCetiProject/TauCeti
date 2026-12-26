/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice

/-!
# Bounded lattices as integral submodules

Let `B → K` be an injective map of commutative rings and `s ∈ B` an element invertible in `K`. A
finite projective lattice `Λ ⊆ K ^ ι` is bounded by `s` when `s B ^ ι ⊆ Λ ⊆ s⁻¹ B ^ ι`
(`TauCeti.ProjectiveLattice.IsBoundedBy`). Multiplying by `s` moves it into `B ^ ι`: the lattices
bounded by `s` correspond to the finitely generated projective submodules `L ⊆ B ^ ι` that contain
`s ^ 2 B ^ ι`, by `L = s Λ`. This removes `K` from the description of bounded lattices, and is
compatible with base change.

## Main declarations

* `TauCeti.ProjectiveLattice.scaledSubmodule`: the submodule `s Λ ∩ B ^ ι` of `B ^ ι`.
* `TauCeti.ProjectiveLattice.boundedByEquiv`: the lattices bounded by `s` are the finitely generated
  projective submodules of `B ^ ι` containing `s ^ 2 B ^ ι`.
* `TauCeti.ProjectiveLattice.scaledSubmodule_baseChange`: for a bounded lattice, base change of `Λ`
  corresponds to the span of the image of `s Λ`.
-/

public section

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] {ι : Type*}

/-- The submodule `s Λ ∩ B ^ ι` of `B ^ ι`, for a lattice `Λ` in `K ^ ι` and `s : B`. When `Λ` is
bounded by `s`, it is `s Λ`. -/
noncomputable def scaledSubmodule (s : B) (Λ : ProjectiveLattice B K (ι → K)) :
    Submodule B (ι → B) :=
  (Λ.toSubmodule.map (LinearMap.lsmul B (ι → K) s)).comap ((Algebra.linearMap B K).compLeft ι)

/-- A vector over `B` lies in `s Λ ∩ B ^ ι` exactly when its image in `K ^ ι` is `s` times a vector
of `Λ`. -/
@[simp]
theorem mem_scaledSubmodule {s : B} {Λ : ProjectiveLattice B K (ι → K)} {x : ι → B} :
    x ∈ Λ.scaledSubmodule s ↔ ∃ v ∈ Λ, s • v = algebraMap B K ∘ x :=
  Iff.rfl

variable [Finite ι] [FaithfulSMul B K] {s : B} {Λ : ProjectiveLattice B K (ι → K)}

/-- When `Λ` is bounded by `s`, the image of `s Λ ∩ B ^ ι` in `K ^ ι` is `s Λ`. -/
theorem IsBoundedBy.map_scaledSubmodule (h : Λ.IsBoundedBy s) :
    (Λ.scaledSubmodule s).map ((Algebra.linearMap B K).compLeft ι) =
      Λ.toSubmodule.map (LinearMap.lsmul B (ι → K) s) := by
  refine Submodule.map_comap_eq_of_le ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [← toSubmodule_standard]
  exact (isBoundedBy_iff.mp h).2 v hv

/-- When `Λ` is bounded by `s`, the submodule `s Λ` contains `s ^ 2 B ^ ι`. -/
theorem IsBoundedBy.mul_self_smul_mem_scaledSubmodule (h : Λ.IsBoundedBy s) (x : ι → B) :
    (s * s) • x ∈ Λ.scaledSubmodule s :=
  mem_scaledSubmodule.mpr ⟨s • algebraMap B K ∘ x,
    (isBoundedBy_iff.mp h).1 _ (mem_standard.mpr fun i ↦ ⟨x i, rfl⟩), by
      ext i
      simp [Algebra.smul_def, mul_assoc]⟩

variable (hs : IsUnit (algebraMap B K s))
include hs

omit [Finite ι] [FaithfulSMul B K] in
/-- Multiplication by `s` on `K ^ ι` is injective when `s` is invertible in `K`. -/
private theorem lsmul_injective : Function.Injective (LinearMap.lsmul B (ι → K) s) := fun v w h ↦
  hs.isSMulRegular (ι → K) (by simpa only [algebraMap_smul, LinearMap.lsmul_apply] using h)

omit [Finite ι] in
/-- A submodule `M` of `K ^ ι` and a submodule `L` of `B ^ ι` with `s M = L` in `K ^ ι` are
isomorphic. -/
private noncomputable def equivOfMapEq {M : Submodule B (ι → K)} {L : Submodule B (ι → B)}
    (h : L.map ((Algebra.linearMap B K).compLeft ι) = M.map (LinearMap.lsmul B (ι → K) s)) :
    M ≃ₗ[B] L :=
  (Submodule.equivMapOfInjective _ (lsmul_injective hs) M).trans <|
    (LinearEquiv.ofEq _ _ h.symm).trans
      (Submodule.equivMapOfInjective _ (FaithfulSMul.algebraMap_injective B K).comp_left L).symm

omit [Finite ι] [FaithfulSMul B K] in
/-- The image `s⁻¹ L` in `K ^ ι` of a submodule `L` of `B ^ ι`, scaled back by `s`, is `L`. -/
private theorem map_comap_lsmul (L : Submodule B (ι → B)) :
    ((L.map ((Algebra.linearMap B K).compLeft ι)).comap (LinearMap.lsmul B (ι → K) s)).map
      (LinearMap.lsmul B (ι → K) s) = L.map ((Algebra.linearMap B K).compLeft ι) :=
  Submodule.map_comap_eq_of_surjective (fun v ↦ ⟨(↑hs.unit⁻¹ : K) • v, by
    rw [LinearMap.lsmul_apply, ← algebraMap_smul K, smul_smul, hs.mul_val_inv, one_smul]⟩) _

omit hs in
/-- When `L` contains `s ^ 2 B ^ ι`, the submodule `s⁻¹ L` contains `s B ^ ι`. -/
private theorem smul_mem_comap_of_mem_standard {L : Submodule B (ι → B)}
    (hL : ∀ x, (s * s) • x ∈ L) {v : ι → K} (hv : v ∈ standard B K ι) : s • v ∈
      (L.map ((Algebra.linearMap B K).compLeft ι)).comap (LinearMap.lsmul B (ι → K) s) := by
  choose x hx using mem_standard.mp hv
  refine ⟨(s * s) • x, hL x, funext fun i ↦ ?_⟩
  simp [← hx, Algebra.smul_def, mul_assoc]

variable (ι) in
/-- **Bounded lattices are integral submodules.** Let `s : B` be invertible in `K`. The lattices
`Λ ⊆ K ^ ι` bounded by `s` correspond to the finitely generated projective submodules `L` of `B ^ ι`
that contain `s ^ 2 B ^ ι`, a lattice `Λ` going to `s Λ`. -/
noncomputable def boundedByEquiv :
    {Λ : ProjectiveLattice B K (ι → K) // Λ.IsBoundedBy s} ≃
      {L : Submodule B (ι → B) // L.FG ∧ Module.Projective B L ∧ ∀ x, (s * s) • x ∈ L} where
  toFun Λ :=
    have e := equivOfMapEq hs Λ.property.map_scaledSubmodule
    ⟨Λ.val.scaledSubmodule s, Module.Finite.iff_fg.mp (.equiv e), .of_equiv e,
      Λ.property.mul_self_smul_mem_scaledSubmodule⟩
  invFun L :=
    have e := equivOfMapEq hs (map_comap_lsmul hs L.val).symm
    ⟨{  toSubmodule :=
          (L.val.map ((Algebra.linearMap B K).compLeft ι)).comap (LinearMap.lsmul B (ι → K) s)
        fg := have := Module.Finite.iff_fg.mpr L.property.1
          Module.Finite.iff_fg.mp (.equiv e.symm)
        projective := have := L.property.2.1
          .of_equiv e.symm
        span_eq_top := by
          rw [eq_top_iff, ← (standard B K ι).span_eq_top, Submodule.span_le]
          intro v hv
          rw [← one_smul K v, ← hs.val_inv_mul, mul_smul, algebraMap_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            (smul_mem_comap_of_mem_standard L.property.2.2 hv)) },
      isBoundedBy_iff.mpr ⟨fun _ hv ↦ smul_mem_comap_of_mem_standard L.property.2.2 hv, by
        rintro v ⟨x, -, hx⟩
        exact mem_standard.mpr fun i ↦ ⟨x i, congrFun hx i⟩⟩⟩
  left_inv Λ := by
    refine Subtype.ext (toSubmodule_injective ?_)
    dsimp only
    rw [Λ.property.map_scaledSubmodule, Submodule.comap_map_eq_of_injective (lsmul_injective hs)]
  right_inv L := by
    refine Subtype.ext ?_
    dsimp only [scaledSubmodule]
    rw [map_comap_lsmul hs, Submodule.comap_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective B K).comp_left]

/-- The submodule of `B ^ ι` attached to a bounded lattice `Λ` is `s Λ`. -/
@[simp]
theorem coe_boundedByEquiv_apply (Λ : {Λ : ProjectiveLattice B K (ι → K) // Λ.IsBoundedBy s}) :
    (boundedByEquiv ι hs Λ).val = Λ.val.scaledSubmodule s :=
  (rfl)

/-- The bounded lattice attached to `L ⊆ B ^ ι` is `s⁻¹ L`. -/
@[simp]
theorem mem_boundedByEquiv_symm_apply
    (L : {L : Submodule B (ι → B) // L.FG ∧ Module.Projective B L ∧ ∀ x, (s * s) • x ∈ L})
    {v : ι → K} :
    v ∈ ((boundedByEquiv ι hs).symm L).val ↔ ∃ x ∈ L.val, algebraMap B K ∘ x = s • v :=
  Iff.rfl

omit hs

section BaseChange

variable {B' K' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K'] [Algebra B B'] [Algebra K K']
  [Algebra B K'] [IsScalarTower B K K'] [IsScalarTower B B' K'] [FaithfulSMul B' K']
  (S : Submonoid B) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']

/-- **Base change of the integral submodule of a bounded lattice.** For `Λ` bounded by `s`, the
submodule of `B' ^ ι` attached to the base change of `Λ` is spanned by the image of `s Λ`. -/
theorem scaledSubmodule_baseChange (h : Λ.IsBoundedBy s) :
    (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).scaledSubmodule (algebraMap B B' s) =
      Submodule.span B' ((algebraMap B B' ∘ ·) '' (Λ.scaledSubmodule s : Set (ι → B))) := by
  refine Submodule.map_injective_of_injective
    (f := (Algebra.linearMap B' K').compLeft ι)
    (FaithfulSMul.algebraMap_injective B' K').comp_left ?_
  rw [(h.baseChange (B' := B') S).map_scaledSubmodule, toSubmodule_baseChange, Submodule.map_span,
    Submodule.map_span]
  -- The image of `s Λ` in `K' ^ ι` is computed through `K ^ ι` or through `B' ^ ι`.
  have hf (v : ι → K) : algebraMap B B' s • (algebraMap K K' ∘ v) = algebraMap K K' ∘ (s • v) := by
    ext i
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hg (x : ι → B) :
      algebraMap B' K' ∘ (algebraMap B B' ∘ x) = algebraMap K K' ∘ (algebraMap B K ∘ x) := by
    ext i
    simp [← IsScalarTower.algebraMap_apply]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxv⟩ := h.map_scaledSubmodule.ge ⟨v, hv, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (hg x).trans ((congrArg (algebraMap K K' ∘ ·) hxv).trans (hf v).symm)⟩
  · rintro ⟨_, ⟨x, ⟨v, hv, hvx⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (hf v).trans ((congrArg (algebraMap K K' ∘ ·) hvx).trans (hg x).symm)⟩

end BaseChange

end TauCeti.ProjectiveLattice
