/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.MonoidSpectrum
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import TauCeti.Algebra.Group.Submonoid.Saturation
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Face
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Faces of a cone and the spectrum of its dual semigroup

Let `i : N →+ V` be an integral lattice, `σ` a cone in `V` and `P = σ^∨ ∩ M` its dual semigroup,
`M = Hom(N, ℤ)`. A face `τ` of `σ` gives the face `P ∩ τ^⊥` of the monoid `P`, the characters of
`P` vanishing on `τ` (`TauCeti.Toric.dualSemigroupFace`), and a face `F` of `P` gives the face
`σ ∩ F^⊥` of `σ`, the points of `σ` on which every character of `F` vanishes
(`TauCeti.Toric.coneFace`). Both maps reverse inclusion, and they form an antitone Galois
connection for every cone.

When `σ` is lattice rational the two maps are inverse to each other
(`TauCeti.Toric.IsLatticeRational.faceOrderIsoDualSemigroup`). Every face of `σ` is cut out by a
character of `P`, which gives `σ ∩ (P ∩ τ^⊥)^⊥ = τ`. Conversely a face `F` of `P` is finitely
generated (Gordan's lemma), so `σ ∩ F^⊥ = σ ∩ m^⊥` for the sum `m` of its generators; and a
character of `P` vanishing on `σ ∩ m^⊥` becomes an element of `P` after subtracting it from a
multiple of `m`, so it is a summand of an element of `F` and lies in `F`.

Composing with the identification of the prime ideals of a monoid with the complements of its
faces (`TauCeti.AddMonoidSpectrum.faceOrderIso`), the faces of a lattice-rational cone are
order-isomorphic to the spectrum `Spec P` of its dual semigroup, by `τ ↦ P ∖ τ^⊥`
(`TauCeti.Toric.IsLatticeRational.faceOrderIsoSpectrum`): the prime ideal of `τ` consists of the
characters of `P` that do not vanish on `τ`, and larger faces give larger primes. In
particular a toric monoid has as many prime ideals as its cone has faces.

Lattice rationality is needed: for the cone spanned by `(1, 0)` and `(1, √2)` in `ℝ²` with lattice
`ℤ²`, no nonzero character vanishes on the ray through `(1, √2)`, so this ray and the whole cone
have the same face `{0}` of `P`.

## Main declarations

* `TauCeti.Toric.dualSemigroupFace`: the face `P ∩ τ^⊥` of the dual semigroup.
* `TauCeti.Toric.coneFace`: the face `σ ∩ F^⊥` of the cone.
* `TauCeti.Toric.gc_dualSemigroupFace_coneFace`: the two maps form an antitone Galois
  connection (`TauCeti.Toric.le_dualSemigroupFace_iff_le_coneFace` states it as an iff).
* `TauCeti.Toric.IsLatticeRational.coneFace_dualSemigroupFace` and
  `TauCeti.Toric.IsLatticeRational.dualSemigroupFace_coneFace`: for a lattice-rational cone the
  two maps are inverse bijections.
* `TauCeti.Toric.IsLatticeRational.faceOrderIsoDualSemigroup`: the faces of `σ` are
  anti-isomorphic to the faces of `P`.
* `TauCeti.Toric.IsLatticeRational.faceOrderIsoSpectrum`: the faces of `σ` are isomorphic to the
  prime ideals of `P`, by `τ ↦ P ∖ τ^⊥`.

## References

* W. Nizioł, *Toric singularities: log-blow-ups and global resolutions*, J. Algebraic Geom. 15
  (2006), Lemma 2.14.
* K. Kato, *Toric singularities*, Amer. J. Math. 116 (1994), (5.1).
* W. Fulton, *Introduction to Toric Varieties*, §1.2 and §3.1.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ : PointedCone ℝ V}

/-- If two characters of the dual semigroup of `σ` have a sum vanishing at a point of `σ`, then the
first vanishes there. -/
private theorem realCharacter_eq_zero_of_add_eq_zero {hi : IsIntegralLattice i} {m m' : N →+ ℤ}
    (hm : m ∈ dualSemigroup hi σ) (hm' : m' ∈ dualSemigroup hi σ) {x : V} (hx : x ∈ σ)
    (h : hi.realCharacter (m + m') x = 0) : hi.realCharacter m x = 0 := by
  rw [map_add, LinearMap.add_apply] at h
  linarith [(mem_dualSemigroup hi m).mp hm hx, (mem_dualSemigroup hi m').mp hm' hx]

/-! ### The face of the dual semigroup attached to a face of the cone -/

variable (hi : IsIntegralLattice i)

/-- The face `P ∩ τ^⊥` of the dual semigroup `P` of `σ` attached to a face `τ` of `σ`: the
characters of `P` vanishing on `τ`. -/
noncomputable def dualSemigroupFace (τ : σ.Face) : SaturatedAddSubmonoid (dualSemigroup hi σ) where
  carrier := {m | ∀ x ∈ τ, hi.realCharacter m x = 0}
  zero_mem' := by simp
  add_mem' {m m'} hm hm' x hx := by simp [hm x hx, hm' x hx]
  addSaturated := AddSubmonoid.AddSaturated.of_left fun m m' h x hx ↦
    realCharacter_eq_zero_of_add_eq_zero m.property m'.property (τ.isFaceOf.le hx)
      (by simpa using h x hx)

variable {hi}

/-- A character of the dual semigroup lies in `P ∩ τ^⊥` exactly when it vanishes on `τ`. -/
@[simp]
theorem mem_dualSemigroupFace {τ : σ.Face} {m : dualSemigroup hi σ} :
    m ∈ dualSemigroupFace hi τ ↔ ∀ x ∈ τ, hi.realCharacter m x = 0 :=
  Iff.rfl

variable (hi) in
/-- Larger faces of the cone give smaller faces of the dual semigroup. -/
theorem dualSemigroupFace_antitone : Antitone (dualSemigroupFace hi (σ := σ)) :=
  fun _ _ hτ _ hm x hx ↦ hm x (hτ hx)

/-! ### The face of the cone attached to a face of the dual semigroup -/

variable (hi) in
/-- The face `σ ∩ F^⊥` of `σ` attached to a face `F` of its dual semigroup: the points of `σ` on
which every character of `F` vanishes. -/
noncomputable def coneFace (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) : σ.Face where
  carrier := {x | x ∈ σ ∧ ∀ m ∈ F, hi.realCharacter m x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, fun m hm ↦ by simp [hx.2 m hm, hy.2 m hm]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem σ c hx.1, fun m hm ↦ by simp [hx.2 m hm]⟩
  isFaceOf := by
    refine ⟨fun x hx ↦ hx.1, fun {x y a} hx hy ha hxy ↦ ⟨hx, fun m hm ↦ ?_⟩⟩
    have h := hxy.2 m hm
    rw [map_add, map_smul, smul_eq_mul] at h
    have hmx := (mem_dualSemigroup hi (m : N →+ ℤ)).mp m.property hx
    have hmy := (mem_dualSemigroup hi (m : N →+ ℤ)).mp m.property hy
    nlinarith

/-- A point lies in `σ ∩ F^⊥` exactly when it lies in `σ` and every character of `F` vanishes
at it. -/
@[simp]
theorem mem_coneFace {F : SaturatedAddSubmonoid (dualSemigroup hi σ)} {x : V} :
    x ∈ coneFace hi F ↔ x ∈ σ ∧ ∀ m ∈ F, hi.realCharacter m x = 0 :=
  Iff.rfl

variable (hi) in
/-- Larger faces of the dual semigroup give smaller faces of the cone. -/
theorem coneFace_antitone : Antitone (coneFace hi (σ := σ)) :=
  fun _ _ hF _ hx ↦ ⟨hx.1, fun m hm ↦ hx.2 m (hF hm)⟩

/-- **The antitone Galois connection** between faces of a cone and faces of its dual semigroup:
`F ⊆ P ∩ τ^⊥` exactly when `τ ⊆ σ ∩ F^⊥`. -/
theorem le_dualSemigroupFace_iff_le_coneFace {τ : σ.Face}
    {F : SaturatedAddSubmonoid (dualSemigroup hi σ)} :
    F ≤ dualSemigroupFace hi τ ↔ τ ≤ coneFace hi F :=
  ⟨fun h _ hx ↦ ⟨τ.isFaceOf.le hx, fun _ hm ↦ h hm _ hx⟩, fun h _ hm _ hx ↦ (h hx).2 _ hm⟩

variable (hi) in
/-- **The antitone Galois connection** between faces of a cone and faces of its dual semigroup,
bundled as a `GaloisConnection` from the faces of `σ` to the order dual of the faces of `P`. -/
theorem gc_dualSemigroupFace_coneFace :
    GaloisConnection (OrderDual.toDual ∘ dualSemigroupFace hi (σ := σ))
      (coneFace hi ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_dualSemigroupFace_iff_le_coneFace

variable (hi) in
/-- A face `τ` of the cone lies in `σ ∩ (P ∩ τ^⊥)^⊥`. -/
theorem le_coneFace_dualSemigroupFace (τ : σ.Face) : τ ≤ coneFace hi (dualSemigroupFace hi τ) :=
  le_dualSemigroupFace_iff_le_coneFace.mp le_rfl

variable (hi) in
/-- A face `F` of the dual semigroup lies in `P ∩ (σ ∩ F^⊥)^⊥`. -/
theorem le_dualSemigroupFace_coneFace (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) :
    F ≤ dualSemigroupFace hi (coneFace hi F) :=
  le_dualSemigroupFace_iff_le_coneFace.mpr le_rfl

/-! ### Lattice-rational cones -/

/-- For a lattice-rational cone, every face `τ` of `σ` is recovered from the face `P ∩ τ^⊥` of the
dual semigroup: `σ ∩ (P ∩ τ^⊥)^⊥ = τ`. -/
@[simp]
theorem IsLatticeRational.coneFace_dualSemigroupFace (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    coneFace hi (dualSemigroupFace hi τ) = τ := by
  refine le_antisymm (fun x hx ↦ ?_) (le_coneFace_dualSemigroupFace hi τ)
  -- `τ = σ ∩ m^⊥` for a character `m ∈ P`, which vanishes on `τ`.
  obtain ⟨m, hm, hτ⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi τ.isFaceOf
  have hmτ : (⟨m, hm⟩ : dualSemigroup hi σ) ∈ dualSemigroupFace hi τ := fun y hy ↦
    ((SetLike.ext_iff.mp hτ y).mpr hy).2
  exact (SetLike.ext_iff.mp hτ x).mp ⟨hx.1, hx.2 _ hmτ⟩

/-- A face `F` of the dual semigroup of a lattice-rational cone `σ` contains a character `m` with
`σ ∩ F^⊥ = σ ∩ m^⊥`: the sum of a finite generating set of `F`. -/
theorem IsLatticeRational.exists_mem_forall_mem_coneFace_iff (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) :
    ∃ m ∈ F, ∀ x ∈ σ, x ∈ coneFace hi F ↔ hi.realCharacter m x = 0 := by
  have := hσ.fg_dualSemigroup hi
  obtain ⟨S, hS, hSfin⟩ := (AddSubmonoid.fg_iff _).mp F.fg
  have hSF : ∀ g ∈ hSfin.toFinset, g ∈ F := fun g hg ↦ by
    have hg' : g ∈ AddSubmonoid.closure S :=
      AddSubmonoid.subset_closure (hSfin.mem_toFinset.mp hg)
    rwa [hS] at hg'
  refine ⟨∑ g ∈ hSfin.toFinset, g, sum_mem hSF, fun x hx ↦
    ⟨fun h ↦ h.2 _ (sum_mem hSF), fun h ↦ ⟨hx, ?_⟩⟩⟩
  -- Every generator is nonnegative at `x` and their sum vanishes there, so each vanishes.
  have hgen : ∀ g ∈ S, hi.realCharacter g x = 0 := by
    simp only [AddSubmonoid.coe_finsetSum, map_sum, LinearMap.sum_apply] at h
    exact fun g hg ↦ (Finset.sum_eq_zero_iff_of_nonneg fun (g : dualSemigroup hi σ) _ ↦
      (mem_dualSemigroup hi _).mp g.property hx).mp h g (hSfin.mem_toFinset.mpr hg)
  intro m hm
  rw [← SaturatedAddSubmonoid.mem_toAddSubmonoid, ← hS] at hm
  induction hm using AddSubmonoid.closure_induction with
  | mem g hg => exact hgen g hg
  | zero => simp
  | add g g' _ _ ihg ihg' => simp [ihg, ihg']

/-- For a lattice-rational cone, every face `F` of the dual semigroup is recovered from the face
`σ ∩ F^⊥` of the cone: `P ∩ (σ ∩ F^⊥)^⊥ = F`. -/
@[simp]
theorem IsLatticeRational.dualSemigroupFace_coneFace (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) :
    dualSemigroupFace hi (coneFace hi F) = F := by
  refine le_antisymm (fun m hm ↦ ?_) (le_dualSemigroupFace_coneFace hi F)
  obtain ⟨g, hgF, hg⟩ := hσ.exists_mem_forall_mem_coneFace_iff hi F
  -- `-m` is nonnegative on `σ ∩ g^⊥ = σ ∩ F^⊥`, so `-m + n • g ∈ P` for some `n`.
  have hneg : -(m : N →+ ℤ) ∈ dualSemigroup hi
      (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter g))) := by
    refine (mem_dualSemigroup hi _).mpr fun x hx ↦ ?_
    rw [map_neg, LinearMap.neg_apply, hm x ((hg x hx.1).mpr hx.2), neg_zero]
  obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg g.property hneg
  -- Then `m + (-m + n • g) = n • g ∈ F`, and `F` is a face.
  have hsum : m + ⟨_, hn⟩ = n • g := Subtype.ext (by simp)
  exact (F.addSaturated (hsum ▸ nsmul_mem hgF n)).1

/-- **Faces of a lattice-rational cone and of its dual semigroup.** For a lattice-rational cone
`σ` with dual semigroup `P`, `τ ↦ P ∩ τ^⊥` is an inclusion-reversing bijection from the faces of
`σ` onto the faces of `P`, with inverse `F ↦ σ ∩ F^⊥`. -/
noncomputable def IsLatticeRational.faceOrderIsoDualSemigroup (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) :
    σ.Face ≃o (SaturatedAddSubmonoid (dualSemigroup hi σ))ᵒᵈ where
  toFun τ := OrderDual.toDual (dualSemigroupFace hi τ)
  invFun F := coneFace hi (OrderDual.ofDual F)
  left_inv := hσ.coneFace_dualSemigroupFace hi
  right_inv F := congrArg OrderDual.toDual (hσ.dualSemigroupFace_coneFace hi (OrderDual.ofDual F))
  map_rel_iff' {τ τ'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ dualSemigroupFace_antitone hi h⟩
    rw [← hσ.coneFace_dualSemigroupFace hi τ, ← hσ.coneFace_dualSemigroupFace hi τ']
    exact coneFace_antitone hi (OrderDual.ofDual_le_ofDual.mpr h)

@[simp]
theorem IsLatticeRational.faceOrderIsoDualSemigroup_apply (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    hσ.faceOrderIsoDualSemigroup hi τ = OrderDual.toDual (dualSemigroupFace hi τ) :=
  (rfl)

@[simp]
theorem IsLatticeRational.faceOrderIsoDualSemigroup_symm_apply (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ)
    (F : (SaturatedAddSubmonoid (dualSemigroup hi σ))ᵒᵈ) :
    (hσ.faceOrderIsoDualSemigroup hi).symm F = coneFace hi (OrderDual.ofDual F) :=
  (rfl)

/-- **Faces of a lattice-rational cone and the spectrum of its dual semigroup.** For a
lattice-rational cone `σ` with dual semigroup `P`, `τ ↦ P ∖ τ^⊥` is an order isomorphism from the
faces of `σ` onto the prime ideals of `P`, ordered by inclusion. -/
noncomputable def IsLatticeRational.faceOrderIsoSpectrum (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) :
    σ.Face ≃o AddMonoidSpectrum (dualSemigroup hi σ) :=
  (hσ.faceOrderIsoDualSemigroup hi).trans (AddMonoidSpectrum.faceOrderIso _).symm

/-- The prime ideal of a face `τ` is the complement of the face `P ∩ τ^⊥`. -/
@[simp]
theorem IsLatticeRational.faceOrderIsoSpectrum_apply (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    hσ.faceOrderIsoSpectrum hi τ = AddMonoidSpectrum.ofFace (dualSemigroupFace hi τ) := by
  simp [faceOrderIsoSpectrum]

/-- The prime ideal of a face `τ` consists of the characters of the dual semigroup that do not
vanish on `τ`. -/
theorem IsLatticeRational.mem_faceOrderIsoSpectrum_asIdeal (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ)
    {τ : σ.Face} {m : dualSemigroup hi σ} :
    m ∈ (hσ.faceOrderIsoSpectrum hi τ).asIdeal ↔ ∃ x ∈ τ, hi.realCharacter m x ≠ 0 := by
  simp [faceOrderIsoSpectrum]

/-- The face of the prime ideal of a face `τ` is `P ∩ τ^⊥`. -/
theorem IsLatticeRational.face_faceOrderIsoSpectrum (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    (hσ.faceOrderIsoSpectrum hi τ).face = dualSemigroupFace hi τ := by
  simp [faceOrderIsoSpectrum]

/-- The face of `σ` attached to a prime ideal `p` of the dual semigroup is `σ ∩ (P ∖ p)^⊥`. -/
@[simp]
theorem IsLatticeRational.faceOrderIsoSpectrum_symm_apply (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ)
    (p : AddMonoidSpectrum (dualSemigroup hi σ)) :
    (hσ.faceOrderIsoSpectrum hi).symm p = coneFace hi p.face := by
  simp [faceOrderIsoSpectrum]

end TauCeti.Toric
