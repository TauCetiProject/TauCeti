/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Geometry.Manifold.ContMDiff.Borel
import TauCeti.Geometry.Manifold.ContMDiff.PartialDeriv

/-!
# Smooth functions with prescribed jets along coordinate faces

Let `ι` be a finite type and let `M` be a manifold. A pair `φ = (i, c)` of an index and a real
number determines the coordinate face `{(t, x) | t i = c}` of `(ι → ℝ) × M`. This file solves the
problem of finding a smooth function `f` on `(ι → ℝ) × M` whose derivatives of all orders in the
direction normal to each of finitely many such faces are prescribed smooth functions. The faces may
be parallel, and they may meet in corners of any codimension.

The faces are whole hyperplanes: the data are given, smooth and compatible, on all of the hyperplane
`t i = c`, and not only on the part of it which bounds an orthant `[0, ∞)^ι` or a cube `[0, 1]^ι`.
For three or more parameters, data given and compatible only on the boundary faces of such a
polytope first have to be extended to the hyperplanes, compatibly; this extension is not done here.

The faces form a set `S : Set (ι × ℝ)`, and the prescribed derivative of order `m` at the face `φ`
is `a φ m : (ι → ℝ) × M → F`, of which only the values on the face matter. If a solution exists,
then where two faces in different directions meet, the mixed derivatives computed from the two sets
of data agree. For a finite set of faces, a σ-compact Hausdorff manifold `M` without boundary, and a
Banach space `F`, this necessary condition is sufficient.

## Main definitions

* `TauCeti.HasFaceJets S a f`: the normal derivatives of `f` at the faces in `S` are the `a φ m`.
* `TauCeti.FaceJetsCompatible S a`: the data agree to all orders where two faces meet.

## Main results

* `TauCeti.HasFaceJets.compatible`: the normal derivatives of a smooth function are compatible.
* `TauCeti.FaceJetsCompatible.exists_contMDiff_hasFaceJets`: compatible smooth data are the normal
  derivatives of a smooth function; `TauCeti.exists_contMDiff_hasFaceJets_iff` is the equivalence.
* `TauCeti.FaceJetsCompatible.exists_contMDiff_hasFaceJets_eqOn`: the relative version, in which the
  solution is also prescribed over a closed subset of `M`.
* `TauCeti.FaceJetsCompatible.exists_contMDiff_hasFaceJets_clm_apply_eqOn`: the relative version for
  the images of the data under linear maps depending on the point of `M`, where only the images,
  and not the data themselves, are assumed to be smooth in that point.
* `TauCeti.HasFaceJets.add`, `TauCeti.HasFaceJets.sub`, `TauCeti.HasFaceJets.const_smul`: face
  jets are linear in the function. `TauCeti.FaceJetsCompatible.add`,
  `TauCeti.FaceJetsCompatible.sub` and `TauCeti.FaceJetsCompatible.const_smul`: compatibility is
  preserved by linear combinations.
* `TauCeti.HasFaceJets.comp_snd`, `TauCeti.FaceJetsCompatible.comp_snd`: both conditions are
  preserved by pulling back along a map to `M`.
* `TauCeti.HasFaceJets.clm_apply`, `TauCeti.FaceJetsCompatible.clm_apply`: both conditions are
  preserved by continuous linear maps between the values, which may depend on the point of `M`.
* `TauCeti.HasFaceJets.hasFaceJets_zero_sub`, `TauCeti.HasFaceJets.add_of_hasFaceJets_zero`: any two
  solutions differ by a function which is flat along the faces, that is with vanishing face jets,
  and adding such a function to a solution gives another solution.
* `TauCeti.HasFaceJets.congr`, `TauCeti.FaceJetsCompatible.congr`: only the values of the data on
  the faces matter.
* `TauCeti.hasFaceJets_insert_iff`, `TauCeti.faceJetsCompatible_insert_iff`: the conditions for
  one more face, as used in induction on a finite set of faces.

## Implementation notes

The faces are treated one at a time. Borel's lemma with parameters in a manifold
(`TauCeti.exists_contMDiff_iteratedDeriv_fst_eq`) corrects a solution for the previous faces to one
which is also right at the new face. The correction vanishes near the previous faces parallel to
the new one. At the other previous faces the compatibility makes the data of the correction flat,
and Borel's lemma preserves flatness, so the correction does not change the derivatives there.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 1.2.6, for
  Borel's lemma.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {ι E H M F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function `f` on `(ι → ℝ) × M` **has the face jets** `a` along the faces in `S`: for every
face `φ = (i, c)` in `S`, the derivative of order `m` of `f` in the coordinate `i`, at a point of
the face `t i = c`, is the value of `a φ m` at this point. -/
def HasFaceJets (S : Set (ι × ℝ)) (a : ι × ℝ → ℕ → (ι → ℝ) × M → F) (f : (ι → ℝ) × M → F) :
    Prop :=
  ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 →
    iteratedDeriv m (fun s ↦ f (update t φ.1 s, x)) φ.2 = a φ m (t, x)

/-- The face jets `a` along the faces in `S` are **compatible**: at the points where two faces `φ`
and `ψ` in `S` with different normal directions meet, the derivative of order `l` normal to `φ` of
the jet of order `m` at `ψ` is the derivative of order `m` normal to `ψ` of the jet of order `l` at
`φ`. For `l = m = 0` this says that the prescribed values agree. -/
def FaceJetsCompatible (S : Set (ι × ℝ)) (a : ι × ℝ → ℕ → (ι → ℝ) × M → F) : Prop :=
  ∀ φ ∈ S, ∀ ψ ∈ S, φ.1 ≠ ψ.1 → ∀ (l m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 → t ψ.1 = ψ.2 →
    iteratedDeriv l (fun s ↦ a ψ m (update t φ.1 s, x)) φ.2 =
      iteratedDeriv m (fun s ↦ a φ l (update t ψ.1 s, x)) ψ.2

variable {S : Set (ι × ℝ)} {a b : ι × ℝ → ℕ → (ι → ℝ) × M → F} {f g : (ι → ℝ) × M → F}

/-- The defining property of `TauCeti.HasFaceJets`. -/
theorem hasFaceJets_iff : HasFaceJets S a f ↔ ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ) (x : M),
    t φ.1 = φ.2 → iteratedDeriv m (fun s ↦ f (update t φ.1 s, x)) φ.2 = a φ m (t, x) :=
  Iff.rfl

/-- The defining property of `TauCeti.FaceJetsCompatible`. -/
theorem faceJetsCompatible_iff : FaceJetsCompatible S a ↔ ∀ φ ∈ S, ∀ ψ ∈ S, φ.1 ≠ ψ.1 →
    ∀ (l m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 → t ψ.1 = ψ.2 →
      iteratedDeriv l (fun s ↦ a ψ m (update t φ.1 s, x)) φ.2 =
        iteratedDeriv m (fun s ↦ a φ l (update t ψ.1 s, x)) ψ.2 :=
  Iff.rfl

/-- On the face, the value of a function is its jet of order zero. -/
theorem HasFaceJets.apply_eq (h : HasFaceJets S a f) {φ : ι × ℝ} (hφ : φ ∈ S) {t : ι → ℝ}
    (ht : t φ.1 = φ.2) (x : M) : f (t, x) = a φ 0 (t, x) := by
  simpa [← ht] using h φ hφ 0 t x ht

/-- A function with prescribed face jets along `T` has them along every subset of `T`. -/
theorem HasFaceJets.mono {T : Set (ι × ℝ)} (h : HasFaceJets T a f) (hST : S ⊆ T) :
    HasFaceJets S a f :=
  fun φ hφ ↦ h φ (hST hφ)

/-- Face jets compatible along `T` are compatible along every subset of `T`. -/
theorem FaceJetsCompatible.mono {T : Set (ι × ℝ)} (h : FaceJetsCompatible T a) (hST : S ⊆ T) :
    FaceJetsCompatible S a :=
  fun φ hφ ψ hψ ↦ h φ (hST hφ) ψ (hST hψ)

/-- Only the values of the face jets on the faces matter. -/
theorem HasFaceJets.congr (h : HasFaceJets S a f)
    (hab : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 → a φ m (t, x) = b φ m (t, x)) :
    HasFaceJets S b f :=
  fun φ hφ m t x ht ↦ (h φ hφ m t x ht).trans (hab φ hφ m t x ht)

/-- Only the values of the face jets on the faces matter for their compatibility. -/
theorem FaceJetsCompatible.congr (h : FaceJetsCompatible S a)
    (hab : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 → a φ m (t, x) = b φ m (t, x)) :
    FaceJetsCompatible S b := by
  intro φ hφ ψ hψ hne l m t x hφt hψt
  have h₁ (s : ℝ) : a ψ m (update t φ.1 s, x) = b ψ m (update t φ.1 s, x) :=
    hab ψ hψ m _ x (by rwa [update_of_ne hne.symm])
  have h₂ (r : ℝ) : a φ l (update t ψ.1 r, x) = b φ l (update t ψ.1 r, x) :=
    hab φ hφ l _ x (by rwa [update_of_ne hne])
  simpa only [h₁, h₂] using h φ hφ ψ hψ hne l m t x hφt hψt

/-- The zero function has vanishing face jets. -/
@[simp]
theorem hasFaceJets_zero : HasFaceJets S (0 : ι × ℝ → ℕ → (ι → ℝ) × M → F) 0 :=
  fun _ _ _ _ _ _ ↦ by simp

/-- The face jets of a multiple of a function are the multiples of its face jets. -/
theorem HasFaceJets.const_smul (h : HasFaceJets S a f) (c : ℝ) : HasFaceJets S (c • a) (c • f) :=
  fun φ hφ m t x ht ↦ (iteratedDeriv_const_smul_field c (fun s ↦ f (update t φ.1 s, x))).trans
    (congrArg (c • ·) (h φ hφ m t x ht))

/-- The zero face jets are compatible. -/
@[simp]
theorem faceJetsCompatible_zero : FaceJetsCompatible S (0 : ι × ℝ → ℕ → (ι → ℝ) × M → F) :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp

/-- Multiples of compatible face jets are compatible. -/
theorem FaceJetsCompatible.const_smul (h : FaceJetsCompatible S a) (c : ℝ) :
    FaceJetsCompatible S (c • a) :=
  fun φ hφ ψ hψ hne l m t x hφt hψt ↦
    (iteratedDeriv_const_smul_field c (fun s ↦ a ψ m (update t φ.1 s, x))).trans <|
      (congrArg (c • ·) (h φ hφ ψ hψ hne l m t x hφt hψt)).trans
        (iteratedDeriv_const_smul_field c (fun s ↦ a φ l (update t ψ.1 s, x))).symm

/-- Face jets can be pulled back along any map between the second factors. -/
theorem HasFaceJets.comp_snd {M' : Type*} (h : HasFaceJets S a f) (g : M' → M) :
    HasFaceJets S (fun φ m p ↦ a φ m (p.1, g p.2)) fun p ↦ f (p.1, g p.2) :=
  fun φ hφ m t x ↦ h φ hφ m t (g x)

/-- Compatibility of face jets is preserved by pulling back along any map between the second
factors. -/
theorem FaceJetsCompatible.comp_snd {M' : Type*} (h : FaceJetsCompatible S a) (g : M' → M) :
    FaceJetsCompatible S fun φ m (p : (ι → ℝ) × M') ↦ a φ m (p.1, g p.2) :=
  fun φ hφ ψ hψ hne l m t x ↦ h φ hφ ψ hψ hne l m t (g x)

/-- Every function has the prescribed face jets along no faces. -/
@[simp]
theorem hasFaceJets_empty : HasFaceJets (∅ : Set (ι × ℝ)) a f :=
  fun _ hφ ↦ hφ.elim

/-- Face jets along no faces are compatible. -/
@[simp]
theorem faceJetsCompatible_empty : FaceJetsCompatible (∅ : Set (ι × ℝ)) a :=
  fun _ hφ ↦ hφ.elim

/-- A function has the prescribed face jets along `insert ψ S` exactly when it has them at `ψ` and
along `S`. -/
theorem hasFaceJets_insert_iff {ψ : ι × ℝ} : HasFaceJets (insert ψ S) a f ↔
    (∀ (m : ℕ) (t : ι → ℝ) (x : M), t ψ.1 = ψ.2 →
      iteratedDeriv m (fun s ↦ f (update t ψ.1 s, x)) ψ.2 = a ψ m (t, x)) ∧
      HasFaceJets S a f :=
  forall_mem_insert

/-- Face jets along `insert ψ S` are compatible exactly when they are compatible along `S` and the
jets at `ψ` are compatible with those at every face of `S` in a different direction. -/
theorem faceJetsCompatible_insert_iff {ψ : ι × ℝ} : FaceJetsCompatible (insert ψ S) a ↔
    (∀ φ ∈ S, φ.1 ≠ ψ.1 → ∀ (l m : ℕ) (t : ι → ℝ) (x : M), t φ.1 = φ.2 → t ψ.1 = ψ.2 →
      iteratedDeriv l (fun s ↦ a ψ m (update t φ.1 s, x)) φ.2 =
        iteratedDeriv m (fun s ↦ a φ l (update t ψ.1 s, x)) ψ.2) ∧
      FaceJetsCompatible S a := by
  refine ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (.inr hφ) ψ (.inl rfl), h.mono (subset_insert ψ S)⟩,
    fun ⟨hψ, hS⟩ φ hφ χ hχ hne l m t x hφt hχt ↦ ?_⟩
  rcases hφ with rfl | hφ <;> rcases hχ with rfl | hχ
  · exact absurd rfl hne
  · exact (hψ χ hχ hne.symm m l t x hχt hφt).symm
  · exact hψ φ hφ hne l m t x hφt hχt
  · exact hS φ hφ χ hχ hne l m t x hφt hχt

/-! ### Linear images of face jets -/

section ClmApply

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

/-- Continuous linear maps `L x`, which may depend on the point `x` of `M`, carry the face jets of a
function to the face jets of its image. No regularity of `f` or `L` in `x` is needed. -/
theorem HasFaceJets.clm_apply (h : HasFaceJets S a f)
    (hf : ∀ x, ContDiff ℝ ∞ fun t ↦ f (t, x)) (L : M → F →L[ℝ] G) :
    HasFaceJets S (fun φ m p ↦ L p.2 (a φ m p)) fun p ↦ L p.2 (f p) :=
  fun φ hφ m t x ht ↦ ((L x).iteratedDeriv_comp_left
    ((hf x).comp_update φ.1 t).contDiffAt (by exact_mod_cast le_top)).trans
      (congrArg (L x) (h φ hφ m t x ht))

/-- Continuous linear maps `L x`, which may depend on the point `x` of `M`, carry compatible face
jets to compatible face jets. -/
theorem FaceJetsCompatible.clm_apply (h : FaceJetsCompatible S a)
    (ha : ∀ φ ∈ S, ∀ m x, ContDiff ℝ ∞ fun t ↦ a φ m (t, x)) (L : M → F →L[ℝ] G) :
    FaceJetsCompatible S fun φ m p ↦ L p.2 (a φ m p) :=
  fun φ hφ ψ hψ hne l m t x hφt hψt ↦ ((L x).iteratedDeriv_comp_left
    ((ha ψ hψ m x).comp_update φ.1 t).contDiffAt (by exact_mod_cast le_top)).trans <|
      (congrArg (L x) (h φ hφ ψ hψ hne l m t x hφt hψt)).trans
        ((L x).iteratedDeriv_comp_left
          ((ha φ hφ l x).comp_update ψ.1 t).contDiffAt (by exact_mod_cast le_top)).symm

end ClmApply

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype ι]

private theorem contMDiff_update_curve (i : ι) (t : ι → ℝ) (x : M) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, ι → ℝ).prod I) ∞ fun s : ℝ ↦ (update t i s, x) :=
  (contMDiff_update_prodMk i).comp (contMDiff_const (c := (t, x)) |>.prodMk contMDiff_id)

private theorem contDiffAt_comp_update (hf : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f) (i : ι)
    (t : ι → ℝ) (x : M) (m : ℕ) (c : ℝ) : ContDiffAt ℝ m (fun s ↦ f (update t i s, x)) c :=
  ((hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.comp_update i t).contDiffAt.of_le
    (by exact_mod_cast le_top)

/-- The jets of a sum are the sums of the jets. -/
theorem HasFaceJets.add (hf : HasFaceJets S a f) (hg : HasFaceJets S b g)
    (hfs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f)
    (hgs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g) : HasFaceJets S (a + b) (f + g) := by
  intro φ hφ m t x ht
  exact (iteratedDeriv_add (contDiffAt_comp_update hfs φ.1 t x m _)
    (contDiffAt_comp_update hgs φ.1 t x m _)).trans
      (congrArg₂ _ (hf φ hφ m t x ht) (hg φ hφ m t x ht))

/-- The jets of a difference are the differences of the jets. -/
theorem HasFaceJets.sub (hf : HasFaceJets S a f) (hg : HasFaceJets S b g)
    (hfs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f)
    (hgs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g) : HasFaceJets S (a - b) (f - g) := by
  intro φ hφ m t x ht
  exact (iteratedDeriv_sub (contDiffAt_comp_update hfs φ.1 t x m _)
    (contDiffAt_comp_update hgs φ.1 t x m _)).trans
      (congrArg₂ _ (hf φ hφ m t x ht) (hg φ hφ m t x ht))

/-- Sums of compatible smooth face jets are compatible. -/
theorem FaceJetsCompatible.add (ha : FaceJetsCompatible S a) (hb : FaceJetsCompatible S b)
    (has : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a φ m))
    (hbs : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (b φ m)) :
    FaceJetsCompatible S (a + b) := by
  intro φ hφ ψ hψ hne l m t x hφt hψt
  exact (iteratedDeriv_add (contDiffAt_comp_update (has ψ hψ m) φ.1 t x l _)
    (contDiffAt_comp_update (hbs ψ hψ m) φ.1 t x l _)).trans <|
      (congrArg₂ _ (ha φ hφ ψ hψ hne l m t x hφt hψt) (hb φ hφ ψ hψ hne l m t x hφt hψt)).trans
        (iteratedDeriv_add (contDiffAt_comp_update (has φ hφ l) ψ.1 t x m _)
          (contDiffAt_comp_update (hbs φ hφ l) ψ.1 t x m _)).symm

/-- Differences of compatible smooth face jets are compatible. -/
theorem FaceJetsCompatible.sub (ha : FaceJetsCompatible S a) (hb : FaceJetsCompatible S b)
    (has : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a φ m))
    (hbs : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (b φ m)) :
    FaceJetsCompatible S (a - b) := by
  intro φ hφ ψ hψ hne l m t x hφt hψt
  exact (iteratedDeriv_sub (contDiffAt_comp_update (has ψ hψ m) φ.1 t x l _)
    (contDiffAt_comp_update (hbs ψ hψ m) φ.1 t x l _)).trans <|
      (congrArg₂ _ (ha φ hφ ψ hψ hne l m t x hφt hψt) (hb φ hφ ψ hψ hne l m t x hφt hψt)).trans
        (iteratedDeriv_sub (contDiffAt_comp_update (has φ hφ l) ψ.1 t x m _)
          (contDiffAt_comp_update (hbs φ hφ l) ψ.1 t x m _)).symm

/-- Adding a function with vanishing face jets does not change the face jets. -/
theorem HasFaceJets.add_of_hasFaceJets_zero (hf : HasFaceJets S a f)
    (hg : HasFaceJets S 0 g) (hfs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f)
    (hgs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g) : HasFaceJets S a (f + g) := by
  simpa using hf.add hg hfs hgs

/-- Two functions with the same face jets differ by a function with vanishing face jets, that is
by a function which is flat along the faces. -/
theorem HasFaceJets.hasFaceJets_zero_sub (hf : HasFaceJets S a f) (hg : HasFaceJets S a g)
    (hfs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f)
    (hgs : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g) : HasFaceJets S 0 (f - g) := by
  simpa using hf.sub hg hfs hgs

/-- **The face jets of a smooth function are compatible**, by the symmetry of its mixed partial
derivatives. -/
theorem HasFaceJets.compatible (h : HasFaceJets S a f)
    (hf : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f) : FaceJetsCompatible S a := by
  intro φ hφ ψ hψ hne l m t x hφt hψt
  have h₁ (s : ℝ) : a ψ m (update t φ.1 s, x) =
      iteratedDeriv m (fun r ↦ f (update (update t φ.1 s) ψ.1 r, x)) ψ.2 :=
    (h ψ hψ m _ x (by rwa [update_of_ne hne.symm])).symm
  have h₂ (r : ℝ) : a φ l (update t ψ.1 r, x) =
      iteratedDeriv l (fun s ↦ f (update (update t ψ.1 r) φ.1 s, x)) φ.2 :=
    (h φ hφ l _ x (by rwa [update_of_ne hne])).symm
  simp only [h₁, h₂]
  exact iteratedDeriv_update_comm l m (hf.of_le (by exact_mod_cast le_top)) hne t x _ _

variable [I.Boundaryless]

/-- The jet of order `m` of a smooth function along the coordinate `i`, at the value `c` of that
coordinate, is smooth. -/
private theorem contMDiff_iteratedDeriv_update_of_smooth
    (hf : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f) (i : ι) (c : ℝ) (m : ℕ) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞
      fun p : (ι → ℝ) × M ↦ iteratedDeriv m (fun s ↦ f (update p.1 i s, p.2)) c :=
  contMDiff_iteratedDeriv_update m (hf.of_le (by simp)) i c

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [CompleteSpace F]

/-- **Prescribed jets along one face.** There is a smooth function `g` with prescribed derivatives
`b m` normal to the face `t j = c`, vanishing for `|t j - c| ≥ δ`, and flat along every face
`t i = d` with `i ≠ j` at which all the functions `b m` are flat along the intersection with the
face `t j = c`. -/
private theorem exists_contMDiff_iteratedDeriv_update_eq {b : ℕ → (ι → ℝ) × M → F}
    (hb : ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (b m)) (j : ι) (c : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ g : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g ∧
      (∀ m t x, t j = c → iteratedDeriv m (fun s ↦ g (update t j s, x)) c = b m (t, x)) ∧
      (∀ t x, δ ≤ |t j - c| → g (t, x) = 0) ∧
      ∀ i ≠ j, ∀ d, (∀ m k t x, t i = d → t j = c →
          iteratedDeriv k (fun s ↦ b m (update t i s, x)) d = 0) →
        ∀ k t x, t i = d → iteratedDeriv k (fun s ↦ g (update t i s, x)) d = 0 := by
  obtain ⟨G, hG, hGj, hGδ, hGγ⟩ := exists_contMDiff_iteratedDeriv_fst_eq hb hδ
  refine ⟨fun p ↦ G (p.1 j - c, (update p.1 j c, p.2)), ?_, fun m t x ht ↦ ?_,
    fun t x ht ↦ hGδ _ _ ht, fun i hi d hflat k t x ht ↦ ?_⟩
  · refine hG.comp (ContMDiff.prodMk ?_ ?_)
    · exact (((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).sub contDiff_const).contMDiff).comp contMDiff_fst
    · exact (contMDiff_update_prodMk j).comp (contMDiff_id.prodMk contMDiff_const)
  · have := congrFun (iteratedDeriv_comp_sub_const m (fun s ↦ G (s, (t, x))) c) c
    simp only [update_self, update_idem]
    rw [← ht, update_eq_self, ht]
    simpa [hGj] using this
  · have := hGγ (fun s ↦ (update (update t j c) i s, x)) d
      (contMDiff_update_curve i _ x).contMDiffAt
      (fun m k ↦ hflat m k (update t j c) x (by rwa [update_of_ne hi]) (update_self ..)) (t j - c) k
    simpa [update_of_ne hi.symm, update_comm hi] using this

omit [DecidableEq ι] [Fintype ι] in
/-- A positive number smaller than the distance from the face `ψ` to its parallels in a finite set
of faces not containing it. -/
private theorem exists_pos_forall_lt_abs_sub (hS : S.Finite) {ψ : ι × ℝ} (hψ : ψ ∉ S) :
    ∃ δ > 0, ∀ φ ∈ S, φ.1 = ψ.1 → δ < |φ.2 - ψ.2| := by
  have hev : ∀ φ ∈ S, ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ.1 = ψ.1 → δ < |φ.2 - ψ.2| := by
    intro φ hφ
    by_cases h1 : φ.1 = ψ.1
    · have h2 : 0 < |φ.2 - ψ.2| :=
        abs_pos.2 (sub_ne_zero.2 fun h2 ↦ hψ (Prod.ext h1 h2 ▸ hφ))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h2)] with δ hδ _ using hδ
    · exact .of_forall fun δ h ↦ absurd h h1
  obtain ⟨δ, h1, h2⟩ := ((hS.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

/-- **Correction at one more face.** If `f` has the prescribed face jets along `S`, then some smooth
function has the prescribed face jets along `insert ψ S`. -/
private theorem HasFaceJets.exists_insert (hfa : HasFaceJets S a f)
    (hf : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f) (hS : S.Finite) {ψ : ι × ℝ} (hψ : ψ ∉ S)
    (h : FaceJetsCompatible (insert ψ S) a)
    (ha : ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a ψ m)) :
    ∃ g : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g ∧
      HasFaceJets (insert ψ S) a g := by
  -- The support of the correction is kept away from the parallel faces.
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_forall_lt_abs_sub hS hψ
  obtain ⟨g, hg, hgj, hgδ, hgi⟩ := exists_contMDiff_iteratedDeriv_update_eq
    (fun m ↦ (ha m).sub (contMDiff_iteratedDeriv_update_of_smooth hf ψ.1 ψ.2 m)) ψ.1 ψ.2 hδ
  refine ⟨f + g, hf.add hg, fun φ hφ m t x ht ↦ ?_⟩
  refine (iteratedDeriv_add (contDiffAt_comp_update hf φ.1 t x m _)
    (contDiffAt_comp_update hg φ.1 t x m _)).trans ?_
  rcases hφ with rfl | hφ
  · rw [hgj m t x ht]
    simp
  · suffices iteratedDeriv m (fun s ↦ g (update t φ.1 s, x)) φ.2 = 0 by
      rw [this, add_zero, hfa φ hφ m t x ht]
    by_cases hφψ : φ.1 = ψ.1
    · -- Near a parallel face the correction vanishes.
      rw [EventuallyEq.iteratedDeriv_eq (g := fun _ ↦ (0 : F)) m]
      · simp
      · have hc : ContinuousAt (fun s : ℝ ↦ |s - ψ.2|) φ.2 := by fun_prop
        filter_upwards [hc.eventually (lt_mem_nhds (hδS φ hφ hφψ))] with s hs
        exact hgδ _ _ (by simpa [← hφψ] using hs.le)
    · -- At the other faces, the compatibility makes the correction flat.
      refine hgi φ.1 hφψ φ.2 (fun m k t x ht hψt ↦ ?_) m t x ht
      refine (iteratedDeriv_sub (contDiffAt_comp_update (ha m) φ.1 t x k φ.2)
        (contDiffAt_comp_update (contMDiff_iteratedDeriv_update_of_smooth hf ψ.1 ψ.2 m) φ.1 t x k
          φ.2)).trans
          (sub_eq_zero.2 ?_)
      rw [iteratedDeriv_update_comm k m (hf.of_le (by exact_mod_cast le_top)) hφψ t x,
        h φ (.inr hφ) ψ (.inl rfl) hφψ k m t x ht hψt]
      congr 1
      funext r
      exact (hfa φ hφ k _ x (by rwa [update_of_ne hφψ])).symm

/-- **Existence of smooth functions with prescribed face jets.** Compatible smooth jets along
finitely many coordinate faces of `(ι → ℝ) × M` are the face jets of a smooth function. -/
theorem FaceJetsCompatible.exists_contMDiff_hasFaceJets (hS : S.Finite)
    (h : FaceJetsCompatible S a)
    (ha : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a φ m)) :
    ∃ f : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f ∧ HasFaceJets S a f := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, contMDiff_const, hasFaceJets_empty⟩
  | @insert ψ S hψ hS ih =>
    obtain ⟨f, hf, hfa⟩ := ih (h.mono (subset_insert ψ S)) fun φ hφ ↦ ha φ (.inr hφ)
    exact hfa.exists_insert hf hS hψ h (ha ψ (.inl rfl))

/-- **Smooth functions with prescribed face jets exist exactly when the jets are compatible.** -/
theorem exists_contMDiff_hasFaceJets_iff (hS : S.Finite)
    (ha : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a φ m)) :
    (∃ f : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f ∧ HasFaceJets S a f) ↔
      FaceJetsCompatible S a :=
  ⟨fun ⟨_, hf, h⟩ ↦ h.compatible hf, fun h ↦ h.exists_contMDiff_hasFaceJets hS ha⟩

/-- **Relative existence of smooth functions with prescribed face jets.** If a smooth function `g`
already has the prescribed face jets at the points over an open subset `U` of `M`, then there is a
smooth function with the prescribed face jets which agrees with `g` over any given closed subset `A`
of `U`. -/
theorem FaceJetsCompatible.exists_contMDiff_hasFaceJets_eqOn (hS : S.Finite)
    (h : FaceJetsCompatible S a)
    (ha : ∀ φ ∈ S, ∀ m, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ (a φ m)) {A U : Set M}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hg : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ g)
    (hga : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ), ∀ x ∈ U, t φ.1 = φ.2 →
      iteratedDeriv m (fun s ↦ g (update t φ.1 s, x)) φ.2 = a φ m (t, x)) :
    ∃ f : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f ∧ HasFaceJets S a f ∧
      ∀ t, ∀ x ∈ A, f (t, x) = g (t, x) := by
  obtain ⟨f, hf, hfa⟩ := h.exists_contMDiff_hasFaceJets hS ha
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤) hA
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hAU)
  refine ⟨fun p ↦ g p + χ p.2 • (f p - g p),
    hg.add ((χ.contMDiff.comp contMDiff_snd).smul (hf.sub hg)), fun φ hφ m t x ht ↦ ?_,
    fun t x hx ↦ by simp [hχ0 hx]⟩
  have hfm := contDiffAt_comp_update hf φ.1 t x m φ.2
  have hgm := contDiffAt_comp_update hg φ.1 t x m φ.2
  rw [iteratedDeriv_fun_add hgm ((hfm.sub hgm).const_smul (χ x)),
    iteratedDeriv_fun_const_smul (hfm.sub hgm), iteratedDeriv_fun_sub hfm hgm,
    hfa φ hφ m t x ht]
  by_cases hx : x ∈ U
  · rw [hga φ hφ m t x hx ht, sub_self, smul_zero, add_zero]
  · have : χ x = 1 := hχ1 hx
    rw [this, one_smul, add_sub_cancel]

/-- **Relative existence of smooth functions with prescribed linear images of face jets.** Let `a`
be compatible face jets, given at each face `φ` by a function `K φ`, and let `g` have these face
jets over an open subset `U` of `M`. If the linear images `L x (K φ (t, x))` and `L x (g (t, x))`
are smooth, there is a smooth function with face jets `L x (a φ m (t, x))` which is equal to
`L x (g (t, x))` over any given closed subset `A` of `U`. The functions `K φ` and `g` themselves are
only assumed to be smooth in `t`, and `g` only at the points of `U`. -/
theorem FaceJetsCompatible.exists_contMDiff_hasFaceJets_clm_apply_eqOn {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : ι × ℝ → ℕ → (ι → ℝ) × M → F'}
    (hS : S.Finite) (h : FaceJetsCompatible S a) (L : M → F' →L[ℝ] F)
    {K : ι × ℝ → (ι → ℝ) × M → F'}
    (hKt : ∀ φ ∈ S, ∀ x, ContDiff ℝ ∞ fun t ↦ K φ (t, x))
    (hLK : ∀ φ ∈ S, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ fun p ↦ L p.2 (K φ p))
    (hKa : ∀ φ ∈ S, HasFaceJets {φ} a (K φ)) {A U : Set M}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) {g : (ι → ℝ) × M → F'}
    (hgt : ∀ x ∈ U, ContDiff ℝ ∞ fun t ↦ g (t, x))
    (hLg : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ fun p ↦ L p.2 (g p))
    (hga : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ), ∀ x ∈ U, t φ.1 = φ.2 →
      iteratedDeriv m (fun s ↦ g (update t φ.1 s, x)) φ.2 = a φ m (t, x)) :
    ∃ f : (ι → ℝ) × M → F, ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, F) ∞ f ∧
      HasFaceJets S (fun φ m p ↦ L p.2 (a φ m p)) f ∧
      ∀ t, ∀ x ∈ A, f (t, x) = L x (g (t, x)) := by
  -- The jets of `L (K φ)` are smooth, and at the face `φ` they are the images of the data.
  let c (φ : ι × ℝ) (m : ℕ) (p : (ι → ℝ) × M) : F :=
    iteratedDeriv m (fun s ↦ L p.2 (K φ (update p.1 φ.1 s, p.2))) φ.2
  have hcK (φ) (hφ : φ ∈ S) (m p) :
      c φ m p = L p.2 (iteratedDeriv m (fun s ↦ K φ (update p.1 φ.1 s, p.2)) φ.2) :=
    (L p.2).iteratedDeriv_comp_left ((hKt φ hφ p.2).comp_update φ.1 p.1).contDiffAt
      (by exact_mod_cast le_top)
  have hca (φ) (hφ : φ ∈ S) (m t x) (ht : t φ.1 = φ.2) : c φ m (t, x) = L x (a φ m (t, x)) := by
    rw [hcK φ hφ, hasFaceJets_iff.1 (hKa φ hφ) φ rfl m t x ht]
  have hcomp : FaceJetsCompatible S c := by
    have h' : FaceJetsCompatible S fun φ m p ↦
        iteratedDeriv m (fun s ↦ K φ (update p.1 φ.1 s, p.2)) φ.2 :=
      h.congr fun φ hφ m t x ht ↦ (hasFaceJets_iff.1 (hKa φ hφ) φ rfl m t x ht).symm
    refine (h'.clm_apply (fun φ hφ m x ↦ ?_) L).congr fun φ hφ m t x _ ↦ (hcK φ hφ m (t, x)).symm
    -- At fixed `x`, the normal derivatives are smooth in the parameters.
    have := contMDiff_iteratedDeriv_update (𝕜 := ℝ) (n := ∞) m (I := 𝓘(ℝ))
      (f := fun p : (ι → ℝ) × ℝ ↦ K φ (p.1, x))
      ((hKt φ hφ x).contMDiff.comp contMDiff_fst) φ.1 φ.2
    exact (this.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))).contDiff
  obtain ⟨f, hf, hfc, hfg⟩ := hcomp.exists_contMDiff_hasFaceJets_eqOn hS
    (fun φ hφ m ↦ contMDiff_iteratedDeriv_update m ((hLK φ hφ).of_le (by simp)) φ.1 φ.2)
    hA hU hAU hLg fun φ hφ m t x hx ht ↦ by
      rw [hca φ hφ m t x ht, ← hga φ hφ m t x hx ht]
      exact (L x).iteratedDeriv_comp_left ((hgt x hx).comp_update φ.1 t).contDiffAt
        (by exact_mod_cast le_top)
  exact ⟨f, hf, hfc.congr hca, hfg⟩

end TauCeti
