/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic

/-!
# Relevant pairs of hermitian spaces and their frames

Let `K` be a commutative ring with an involution `σ` (the conjugation of a quadratic field
extension, or the exchange of factors of the split algebra `F × F`), and let `W`, `V` be hermitian
spaces over `K` (signed hermitian spaces of sign `1`). Following Gan, Gross and Prasad, a linear
map `i : W → V` makes `(W, V)` a **relevant pair of codimension `2 r + 1`** if `i` is isometric
and the orthogonal complement of `i W` is isometric to the **relevant complement**
`H^r ⊥ ⟨a⟩`: the orthogonal sum of `r` hyperbolic planes and a line `⟨a⟩`, whose form
`σ x * a * y` has a unit `a = σ a`. This is the configuration of the restriction problem for
`U(W) ⊂ U(V)` and of its Bessel subgroups.

A **frame** of such a pair chooses the complement explicitly: a hyperbolic frame
`x₁, …, x_r, y₁, …, y_r` (`h xᵢ yⱼ = δᵢⱼ`, the other pairings zero) and a vector `e` with unit
norm `h e e`, all orthogonal to each other and to `i W`, which together with `i W` span `V`. The
isotropic flag `⟨x₁⟩ ⊂ ⟨x₁, x₂⟩ ⊂ ⋯` and the vector `e` are the data from which the Bessel subgroup
and its character are built. On a module over the split algebra the norm condition is not
`e ≠ 0`: over `F × F` with the involution exchanging the factors, `e = (1, 0)` spans no line
`⟨a⟩`, as `h e e = 0`.

## Main definitions

* `TauCeti.SignedHermitianSpace.relevantComplement K σ r a ha hu`: the hermitian space
  `H^r ⊥ ⟨a⟩` on `((Fin r → K) × (Fin r → K)) × (Fin 1 → K)`.
* `TauCeti.SignedHermitianSpace.IsRelevantPair HW HV i r`: `i` is isometric and `(i W)ᗮ` is
  isometric to some `H^r ⊥ ⟨a⟩`.
* `TauCeti.SignedHermitianSpace.RelevantFrame HW HV i r`: a frame of the relevant pair, with
  `@[ext]`: two frames with the same hyperbolic frame and line vector are equal.
* `TauCeti.SignedHermitianSpace.relevantComplementMap K x y e`: the map `H^r ⊥ ⟨a⟩ → V` of a
  frame, `((u, v), c) ↦ ∑ uᵢ xᵢ + ∑ vᵢ yᵢ + c e`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.isometryEquiv`: a frame identifies `V` with the
  orthogonal sum `W ⊥ (H^r ⊥ ⟨h e e⟩)`, extending `i`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.standard`: the standard frame of
  `W ↪ W ⊥ (H^r ⊥ ⟨a⟩)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.map`: transport of frames along isometries
  intertwining the embeddings, with its identity and composition laws.

## Main statements

* `TauCeti.SignedHermitianSpace.isRelevantPair_iff_exists_isometryEquiv`: relevance in terms of
  the hermitian space carried by the orthogonal complement `(i W)ᗮ`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.isRelevantPair`: a frame forgets to relevance.
* `TauCeti.SignedHermitianSpace.IsRelevantPair.nonempty_relevantFrame`: over a field, for
  finite-dimensional `W`, every relevant pair has a frame
  (`TauCeti.SignedHermitianSpace.isRelevantPair_iff_nonempty_relevantFrame`).
* `TauCeti.SignedHermitianSpace.RelevantFrame.finrank_eq`,
  `TauCeti.SignedHermitianSpace.IsRelevantPair.finrank_eq`: `dim V = dim W + 2 r + 1`.
* `TauCeti.SignedHermitianSpace.IsRelevantPair.map`: relevance is invariant under isometries
  intertwining the embeddings.

The forms here are `σ`-semilinear in the first variable. Gan, Gross and Prasad use forms linear in
the first variable; the slot exchange `h(x, y) = k(y, x)` preserves isometries and orthogonal
complements (`TauCeti.SignedHermitianSpace.forall_flip_form_map_eq_iff`,
`TauCeti.SignedHermitianSpace.orthogonalBilin_flip_form`), and a hyperbolic frame of sign `1` is
one for either convention, so the notions agree.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §2 and §12.
-/

public section

open Module

namespace TauCeti

namespace SignedHermitianSpace

section CommRing

variable {K W V W' V' W'' V'' : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  [AddCommGroup W'] [Module K W'] [AddCommGroup V'] [Module K V']
  [AddCommGroup W''] [Module K W''] [AddCommGroup V''] [Module K V'']
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}

/-! ### Frames of relevant pairs -/

variable (K) in
/-- The map `H^r ⊥ ⟨a⟩ → V` of families `x`, `y` and a vector `e`:
`((u, v), c) ↦ ∑ uᵢ xᵢ + ∑ vᵢ yᵢ + c e`. For a frame of a relevant pair it is an isometry onto
the orthogonal complement of the smaller space
(`TauCeti.SignedHermitianSpace.RelevantFrame.range_relevantComplementMap`). -/
def relevantComplementMap {r : ℕ} (x y : Fin r → V) (e : V) :
    ((Fin r → K) × (Fin r → K)) × (Fin 1 → K) →ₗ[K] V :=
  (hyperbolicFrameMap K x y).coprod ((LinearMap.proj 0).smulRight e)

variable (K) in
/-- The map of a frame sends `((u, v), c)` to `∑ uᵢ xᵢ + ∑ vᵢ yᵢ + c e`. -/
@[simp]
theorem relevantComplementMap_apply {r : ℕ} (x y : Fin r → V) (e : V)
    (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    relevantComplementMap K x y e p = ∑ j, p.1.1 j • x j + ∑ j, p.1.2 j • y j + p.2 0 • e := by
  simp [relevantComplementMap]

variable (K) in
/-- The range of the map of a frame is the span of the hyperbolic frame and the line vector. -/
theorem range_relevantComplementMap {r : ℕ} (x y : Fin r → V) (e : V) :
    LinearMap.range (relevantComplementMap K x y e) =
      LinearMap.range (hyperbolicFrameMap K x y) ⊔ K ∙ e := by
  rw [relevantComplementMap, LinearMap.range_coprod]
  congr 1
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨c, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact ⟨fun _ ↦ c, by simp⟩

variable (K) in
/-- The map of the images of families under a linear map `g` is `g` composed with their map. -/
theorem relevantComplementMap_comp {r : ℕ} (g : V →ₗ[K] V') (x y : Fin r → V) (e : V) :
    relevantComplementMap K (g ∘ x) (g ∘ y) (g e) = g ∘ₗ relevantComplementMap K x y e :=
  LinearMap.ext fun p ↦ by simp [map_sum]

variable (K) in
/-- The map of the standard basis of `H^r ⊥ ⟨a⟩` (the standard hyperbolic frame and the vector
`1` of the line) is the identity. -/
theorem relevantComplementMap_single (r : ℕ) :
    relevantComplementMap K
      (fun k ↦ (((Pi.single k 1, 0), 0) : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)))
      (fun k ↦ ((0, Pi.single k 1), 0)) (0, fun _ ↦ 1) = LinearMap.id :=
  LinearMap.ext fun p ↦ by
    rw [relevantComplementMap_apply, LinearMap.id_apply]
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      simp [Finset.sum_apply, Pi.single_apply]
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
      simp [Finset.sum_apply, Pi.single_apply]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      rw [Subsingleton.elim k 0]
      simp

variable (HW HV) in
/-- A **frame** of a relevant pair `i : W → V` of codimension `2 r + 1`: a hyperbolic frame
`x`, `y` of `V` indexed by `Fin r` and a vector `e` with unit norm `h e e`, orthogonal to each
other and to `i W`, such that `i W`, the frame and `e` span `V`; the map `i` is isometric. Two
frames with the same vectors are equal (`TauCeti.SignedHermitianSpace.RelevantFrame.ext`). -/
@[ext]
structure RelevantFrame (i : W →ₗ[K] V) (r : ℕ) where
  /-- The isotropic vectors `x₁, …, x_r` spanning the isotropic flag. -/
  x : Fin r → V
  /-- The dual isotropic vectors `y₁, …, y_r`, with `h xᵢ yⱼ = δᵢⱼ`. -/
  y : Fin r → V
  /-- The vector spanning the line. -/
  e : V
  /-- The embedding is isometric. -/
  map_app : ∀ w w', HV.form (i w) (i w') = HW.form w w'
  /-- The families `x`, `y` form a hyperbolic frame. -/
  isHyperbolicFrame : HV.IsHyperbolicFrame x y
  /-- The norm `h e e` is a unit. -/
  isUnit_form_self : IsUnit (HV.form e e)
  /-- The vectors `xⱼ` are orthogonal to `e`. -/
  form_x_e : ∀ j, HV.form (x j) e = 0
  /-- The vectors `yⱼ` are orthogonal to `e`. -/
  form_y_e : ∀ j, HV.form (y j) e = 0
  /-- The vectors `xⱼ` are orthogonal to the smaller space. -/
  form_apply_x : ∀ w j, HV.form (i w) (x j) = 0
  /-- The vectors `yⱼ` are orthogonal to the smaller space. -/
  form_apply_y : ∀ w j, HV.form (i w) (y j) = 0
  /-- The vector `e` is orthogonal to the smaller space. -/
  form_apply_e : ∀ w, HV.form (i w) e = 0
  /-- The smaller space, the hyperbolic frame and `e` span `V`. -/
  sup_eq_top : LinearMap.range i ⊔ LinearMap.range (relevantComplementMap K x y e) = ⊤

namespace RelevantFrame

variable {i : W →ₗ[K] V} {r : ℕ} (f : RelevantFrame HW HV i r)

/-- The norm `h e e` of the line vector of a frame is fixed by the involution. -/
theorem apply_form_self : σ (HV.form f.e f.e) = HV.form f.e f.e := by
  simpa using HV.apply_form_self f.e

/-- The vectors of a frame are orthogonal to the smaller space. -/
theorem form_apply_relevantComplementMap (w : W)
    (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    HV.form (i w) (relevantComplementMap K f.x f.y f.e p) = 0 := by
  simp [map_sum, f.form_apply_x, f.form_apply_y, f.form_apply_e]

/-- **The complement of a frame.** The map `H^r ⊥ ⟨h e e⟩ → V` of a frame has image the
orthogonal complement of `i W`. -/
theorem range_relevantComplementMap :
    LinearMap.range (relevantComplementMap K f.x f.y f.e) =
      (LinearMap.range i).orthogonalBilin HV.form := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact Submodule.mem_orthogonalBilin.2 fun _ ⟨w, hw⟩ ↦
      hw ▸ f.form_apply_relevantComplementMap w p
  -- Write `v = i w + j p`; pairing with `i W` shows `h w' w = 0` for all `w'`, so `w = 0`.
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (f.sup_eq_top ▸ Submodule.mem_top (x := v))
  have hw : w = 0 := HW.separatingRight w fun w' ↦ by
    have := (Submodule.mem_orthogonalBilin.1 hv) (i w') ⟨w', rfl⟩
    rwa [map_add, f.form_apply_relevantComplementMap, add_zero, f.map_app] at this
  simp [hw]

/-! ### Transport along isometries -/

variable {HW' : SignedHermitianSpace K W' σ 1} {HV' : SignedHermitianSpace K V' σ 1}
  {HW'' : SignedHermitianSpace K W'' σ 1} {HV'' : SignedHermitianSpace K V'' σ 1}
  {i' : W' →ₗ[K] V'} {i'' : W'' →ₗ[K] V''}

/-- **Transport of frames.** Isometries `φ : W ≅ W'` and `ψ : V ≅ V'` with `ψ ∘ i = i' ∘ φ`
carry a frame of `i` to the frame `ψ ∘ x`, `ψ ∘ y`, `ψ e` of `i'`. -/
def map (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV') (hi : ∀ w, ψ (i w) = i' (φ w)) :
    RelevantFrame HW' HV' i' r where
  x := ψ ∘ f.x
  y := ψ ∘ f.y
  e := ψ f.e
  map_app w w' := by
    rw [← φ.apply_symm_apply w, ← φ.apply_symm_apply w', ← hi, ← hi, ψ.map_app, φ.map_app,
      f.map_app]
  isHyperbolicFrame := f.isHyperbolicFrame.map (f := ψ.toLinearEquiv.toLinearMap) ψ.map_app
  isUnit_form_self := by simpa [ψ.map_app] using f.isUnit_form_self
  form_x_e j := by simpa [ψ.map_app] using f.form_x_e j
  form_y_e j := by simpa [ψ.map_app] using f.form_y_e j
  form_apply_x w j := by
    rw [← φ.apply_symm_apply w, ← hi, Function.comp_apply, ψ.map_app]
    exact f.form_apply_x _ j
  form_apply_y w j := by
    rw [← φ.apply_symm_apply w, ← hi, Function.comp_apply, ψ.map_app]
    exact f.form_apply_y _ j
  form_apply_e w := by
    rw [← φ.apply_symm_apply w, ← hi, ψ.map_app]
    exact f.form_apply_e _
  sup_eq_top := by
    have hrange : LinearMap.range i' = (LinearMap.range i).map ψ.toLinearEquiv.toLinearMap := by
      rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top i'
        (LinearEquiv.range φ.toLinearEquiv)]
      exact congrArg LinearMap.range (LinearMap.ext fun w ↦ (hi w).symm)
    have hj : relevantComplementMap K (ψ ∘ f.x) (ψ ∘ f.y) (ψ f.e) =
        ψ.toLinearEquiv.toLinearMap ∘ₗ relevantComplementMap K f.x f.y f.e :=
      relevantComplementMap_comp K ψ.toLinearEquiv.toLinearMap f.x f.y f.e
    rw [hrange, hj, LinearMap.range_comp, ← Submodule.map_sup, f.sup_eq_top, Submodule.map_top,
      LinearEquiv.range]

/-- The transported frame has hyperbolic vectors `ψ ∘ x`. -/
@[simp]
theorem map_x (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) : (f.map φ ψ hi).x = ψ ∘ f.x :=
  (rfl)

/-- The transported frame has dual hyperbolic vectors `ψ ∘ y`. -/
@[simp]
theorem map_y (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) : (f.map φ ψ hi).y = ψ ∘ f.y :=
  (rfl)

/-- The transported frame has line vector `ψ e`. -/
@[simp]
theorem map_e (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) : (f.map φ ψ hi).e = ψ f.e :=
  (rfl)

/-- Transport along the identity isometries is the identity. -/
@[simp]
theorem map_refl :
    f.map (IsometryEquiv.refl HW) (IsometryEquiv.refl HV)
      (fun w ↦ by rw [IsometryEquiv.refl_apply, IsometryEquiv.refl_apply]) = f := by
  ext <;> simp

/-- Transport along a composite is the composite of the transports. -/
theorem map_map (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) (φ' : IsometryEquiv HW' HW'') (ψ' : IsometryEquiv HV' HV'')
    (hi' : ∀ w, ψ' (i' w) = i'' (φ' w)) :
    (f.map φ ψ hi).map φ' ψ' hi' =
      f.map (φ.trans φ') (ψ.trans ψ') fun w ↦ by simp [IsometryEquiv.trans_apply, hi, hi'] := by
  ext <;> simp [IsometryEquiv.trans_apply]

end RelevantFrame

variable [RingHomInvPair σ σ]

/-! ### The relevant complement `H^r ⊥ ⟨a⟩` -/

variable (K σ) in
/-- The **relevant complement** `H^r ⊥ ⟨a⟩` of codimension `2 r + 1`: the orthogonal sum of the
hyperbolic space `H^r` on `(Fin r → K) × (Fin r → K)` and the line `⟨a⟩` on `Fin 1 → K`, with
form `σ x * a * y`, for a unit `a` fixed by `σ`. -/
def relevantComplement (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) :
    SignedHermitianSpace K (((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) σ 1 :=
  (hyperbolic K σ 1 (Fin r)).prod
    (diagonal σ 1 (fun _ ↦ a) (fun _ ↦ by rw [one_smul, ha]) fun _ ↦ hu.mem_nonZeroDivisors)

/-- The form of `H^r ⊥ ⟨a⟩` is `∑ (σ uᵢ v'ᵢ + σ vᵢ u'ᵢ) + σ c a c'` on `((u, v), c)` and
`((u', v'), c')`. -/
@[simp]
theorem relevantComplement_form_apply (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a)
    (p q : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    (relevantComplement K σ r a ha hu).form p q =
      ∑ j, (σ (p.1.1 j) * q.1.2 j + σ (p.1.2 j) * q.1.1 j) + σ (p.2 0) * a * q.2 0 := by
  simp [relevantComplement]

/-! ### Relevant pairs -/

variable (HW HV) in
/-- A **relevant pair** of hermitian spaces of codimension `2 r + 1`: the map `i : W → V` is
isometric, and the orthogonal complement `(i W)ᗮ` is the isometric image of a relevant
complement `H^r ⊥ ⟨a⟩`, under a map `j`. The map `j` is automatically injective
(`TauCeti.SignedHermitianSpace.injective_of_form_apply_eq`), so `(i W)ᗮ` is isometric to
`H^r ⊥ ⟨a⟩` (`TauCeti.SignedHermitianSpace.isRelevantPair_iff_exists_isometryEquiv`). -/
structure IsRelevantPair (i : W →ₗ[K] V) (r : ℕ) : Prop where
  /-- The embedding is isometric. -/
  map_app : ∀ w w', HV.form (i w) (i w') = HW.form w w'
  /-- The orthogonal complement of the image is the isometric image of `H^r ⊥ ⟨a⟩`. -/
  exists_complement : ∃ (a : K) (ha : σ a = a) (hu : IsUnit a)
    (j : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K) →ₗ[K] V),
    (∀ p q, HV.form (j p) (j q) = (relevantComplement K σ r a ha hu).form p q) ∧
      LinearMap.range j = (LinearMap.range i).orthogonalBilin HV.form

/-- **Relevance from the complement.** A linear map `i` makes `(W, V)` a relevant pair of
codimension `2 r + 1` exactly when it is isometric and the form of `V` restricted to the
orthogonal complement `(i W)ᗮ` is nondegenerate and isometric to some `H^r ⊥ ⟨a⟩`. -/
theorem isRelevantPair_iff_exists_isometryEquiv {i : W →ₗ[K] V} {r : ℕ} :
    IsRelevantPair HW HV i r ↔ (∀ w w', HV.form (i w) (i w') = HW.form w w') ∧
      ∃ (a : K) (ha : σ a = a) (hu : IsUnit a)
        (hC : (HV.form.domRestrict₁₂ ((LinearMap.range i).orthogonalBilin HV.form)
          ((LinearMap.range i).orthogonalBilin HV.form)).SeparatingLeft),
        Nonempty (IsometryEquiv (HV.restrict _ hC) (relevantComplement K σ r a ha hu)) := by
  set C := (LinearMap.range i).orthogonalBilin HV.form
  refine ⟨fun ⟨hi, a, ha, hu, j, hj, hjC⟩ ↦ ⟨hi, a, ha, hu, ?_⟩,
    fun ⟨hi, a, ha, hu, hC, ⟨φ⟩⟩ ↦ ⟨hi, a, ha, hu, C.subtype ∘ₗ φ.symm.toLinearEquiv.toLinearMap,
      fun p q ↦ ?_, ?_⟩⟩
  · -- `j` is an isometry of `H^r ⊥ ⟨a⟩` onto `C`, through which `C` inherits nondegeneracy.
    have hinj := injective_of_form_apply_eq (H₁ := relevantComplement K σ r a ha hu) hj
    let ψ : (((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) ≃ₗ[K] C :=
      (LinearEquiv.ofInjective j hinj).trans (LinearEquiv.ofEq _ _ hjC)
    have hψ (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) : (ψ p : V) = j p := by
      simp [ψ]
    have hC : (HV.form.domRestrict₁₂ C C).SeparatingLeft := fun v hv ↦ by
      obtain ⟨p, rfl⟩ := ψ.surjective v
      have hp : p = 0 := (relevantComplement K σ r a ha hu).separatingLeft p fun q ↦ by
        rw [← hj, ← hψ, ← hψ]
        exact hv (ψ q)
      simp [hp]
    exact ⟨hC, ⟨(IsometryEquiv.mk ψ fun p q ↦ by simp [hψ, hj]).symm⟩⟩
  · rw [← φ.symm.map_app p q, restrict_form_apply]
    simp
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- **Transport of relevance.** Relevance is invariant under isometries `φ : W ≅ W'` and
`ψ : V ≅ V'` intertwining the embeddings. -/
theorem IsRelevantPair.map {HW' : SignedHermitianSpace K W' σ 1}
    {HV' : SignedHermitianSpace K V' σ 1} {i : W →ₗ[K] V} {i' : W' →ₗ[K] V'} {r : ℕ}
    (h : IsRelevantPair HW HV i r) (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) : IsRelevantPair HW' HV' i' r := by
  obtain ⟨hmap, a, ha, hu, j, hj, hjC⟩ := h
  refine ⟨fun w w' ↦ ?_, a, ha, hu, ψ.toLinearEquiv.toLinearMap ∘ₗ j,
    fun p q ↦ by simpa [ψ.map_app] using hj p q, ?_⟩
  · rw [← φ.apply_symm_apply w, ← φ.apply_symm_apply w', ← hi, ← hi, ψ.map_app, φ.map_app,
      hmap]
  · ext v
    rw [LinearMap.range_comp, hjC, Submodule.mem_map, Submodule.mem_orthogonalBilin]
    constructor
    · rintro ⟨u, hu, rfl⟩ _ ⟨w, rfl⟩
      have := (Submodule.mem_orthogonalBilin.1 hu) (i (φ.symm w)) ⟨_, rfl⟩
      rwa [← ψ.map_app, hi, φ.apply_symm_apply] at this
    · intro hv
      refine ⟨ψ.symm v, Submodule.mem_orthogonalBilin.2 fun _ ⟨w, hw⟩ ↦ ?_, by simp⟩
      have := hv (i' (φ w)) ⟨_, rfl⟩
      rwa [← hi, ← ψ.apply_symm_apply v, ψ.map_app, hw] at this

namespace RelevantFrame

variable {i : W →ₗ[K] V} {r : ℕ} (f : RelevantFrame HW HV i r)

/-- The map of a frame is an isometry from `H^r ⊥ ⟨h e e⟩`. -/
theorem form_relevantComplementMap (p q : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) :
    HV.form (relevantComplementMap K f.x f.y f.e p) (relevantComplementMap K f.x f.y f.e q) =
      (relevantComplement K σ r (HV.form f.e f.e) f.apply_form_self f.isUnit_form_self).form
        p q := by
  have hxe (j : Fin r) : HV.form f.e (f.x j) = 0 := HV.isRefl _ _ (f.form_x_e j)
  have hye (j : Fin r) : HV.form f.e (f.y j) = 0 := HV.isRefl _ _ (f.form_y_e j)
  have hH := f.isHyperbolicFrame.form_hyperbolicFrameMap p.1 q.1
  simp only [hyperbolicFrameMap_apply, hyperbolic_form_apply, one_smul] at hH
  simp only [relevantComplementMap_apply, relevantComplement_form_apply, map_add,
    LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
    smul_eq_mul, f.form_x_e, f.form_y_e, hxe, hye, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, RingHom.id_apply]
  rw [← hH]
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  ring

/-- The map of a frame is injective. -/
theorem injective_relevantComplementMap :
    Function.Injective (relevantComplementMap K f.x f.y f.e) :=
  injective_of_form_apply_eq f.form_relevantComplementMap

include f in
/-- **A frame forgets to relevance.** -/
theorem isRelevantPair : IsRelevantPair HW HV i r :=
  ⟨f.map_app, _, f.apply_form_self, f.isUnit_form_self, _, f.form_relevantComplementMap,
    f.range_relevantComplementMap⟩

/-- **The model of a framed pair.** A frame identifies `V` with the orthogonal sum
`W ⊥ (H^r ⊥ ⟨h e e⟩)`, by `(w, p) ↦ i w + j p` for the map `j` of the frame. -/
noncomputable def isometryEquiv :
    IsometryEquiv (HW.prod (relevantComplement K σ r (HV.form f.e f.e) f.apply_form_self
      f.isUnit_form_self)) HV :=
  IsometryEquiv.ofSurjective _ (form_coprod_apply f.map_app f.form_relevantComplementMap
    f.form_apply_relevantComplementMap) (by
      rw [← LinearMap.range_eq_top, LinearMap.range_coprod, f.sup_eq_top])

/-- The model of a framed pair sends `(w, p)` to `i w + j p`. -/
@[simp]
theorem isometryEquiv_apply (p : W × (((Fin r → K) × (Fin r → K)) × (Fin 1 → K))) :
    f.isometryEquiv p = i p.1 + relevantComplementMap K f.x f.y f.e p.2 := by
  simp [isometryEquiv]

include f in
/-- **The rank of a relevant pair.** If `V` has a frame relative to a finite free `W`, then
`dim V = dim W + 2 r + 1`. -/
theorem finrank_eq [Nontrivial K] [Module.Free K W] [Module.Finite K W] :
    finrank K V = finrank K W + 2 * r + 1 := by
  rw [← f.isometryEquiv.toLinearEquiv.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_fin_fun]
  ring

/-! ### The standard frame -/

variable (HW) in
/-- The **standard frame** of `W ↪ W ⊥ (H^r ⊥ ⟨a⟩)`: the standard hyperbolic frame of `H^r`
and the vector `1` of the line `⟨a⟩`. -/
noncomputable def standard (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) :
    RelevantFrame HW (HW.prod (relevantComplement K σ r a ha hu))
      (LinearMap.inl K W (((Fin r → K) × (Fin r → K)) × (Fin 1 → K))) r where
  x j := (0, ((Pi.single j 1, 0), 0))
  y j := (0, ((0, Pi.single j 1), 0))
  e := (0, (0, fun _ ↦ 1))
  map_app w w' := by simp
  isHyperbolicFrame := by
    classical
    exact ⟨fun j k ↦ by simp, fun j k ↦ by simp, fun j k ↦ by
      simp [Pi.single_apply, eq_comm]⟩
  isUnit_form_self := by simpa using hu
  form_x_e j := by simp
  form_y_e j := by simp
  form_apply_x w j := by simp
  form_apply_y w j := by simp
  form_apply_e w := by simp
  sup_eq_top := by
    have h := (relevantComplementMap_comp K (LinearMap.inr K W _) _ _ _).trans
      (congrArg _ (relevantComplementMap_single K r))
    rw [LinearMap.comp_id] at h
    exact h.symm ▸ LinearMap.sup_range_inl_inr

variable (HW) in
/-- The hyperbolic vectors `xⱼ` of the standard frame are the vectors `((eⱼ, 0), 0)` of
`H^r ⊥ ⟨a⟩`. -/
@[simp]
theorem standard_x (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) (j : Fin r) :
    (standard HW r a ha hu).x j = (0, ((Pi.single j 1, 0), 0)) :=
  (rfl)

variable (HW) in
/-- The dual hyperbolic vectors `yⱼ` of the standard frame are the vectors `((0, eⱼ), 0)` of
`H^r ⊥ ⟨a⟩`. -/
@[simp]
theorem standard_y (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) (j : Fin r) :
    (standard HW r a ha hu).y j = (0, ((0, Pi.single j 1), 0)) :=
  (rfl)

variable (HW) in
/-- The line vector of the standard frame is the vector `1` of the line `⟨a⟩`. -/
@[simp]
theorem standard_e (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) :
    (standard HW r a ha hu).e = (0, (0, fun _ ↦ 1)) :=
  (rfl)

end RelevantFrame

variable (HW) in
/-- The standard embedding `W ↪ W ⊥ (H^r ⊥ ⟨a⟩)` is a relevant pair of codimension `2 r + 1`. -/
theorem isRelevantPair_inl (r : ℕ) (a : K) (ha : σ a = a) (hu : IsUnit a) :
    IsRelevantPair HW (HW.prod (relevantComplement K σ r a ha hu))
      (LinearMap.inl K W (((Fin r → K) × (Fin r → K)) × (Fin 1 → K))) r :=
  (RelevantFrame.standard HW r a ha hu).isRelevantPair

end CommRing

/-! ### Frames over a field -/

section Field

variable {K W V : Type*} [Field K] {σ : K →+* K} [RingHomInvPair σ σ]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1} {i : W →ₗ[K] V} {r : ℕ}

/-- **Every relevant pair has a frame.** Over a field, if `i : W → V` makes `(W, V)` a relevant
pair with `W` finite-dimensional, the standard hyperbolic frame and line vector of
`H^r ⊥ ⟨a⟩ ≅ (i W)ᗮ` form a frame of the pair. -/
theorem IsRelevantPair.nonempty_relevantFrame [FiniteDimensional K W]
    (h : IsRelevantPair HW HV i r) : Nonempty (RelevantFrame HW HV i r) := by
  obtain ⟨hmap, a, ha, hu, j, hj, hjC⟩ := h
  have hij (w : W) (p : ((Fin r → K) × (Fin r → K)) × (Fin 1 → K)) : HV.form (i w) (j p) = 0 :=
    Submodule.mem_orthogonalBilin.1 (hjC.le (LinearMap.mem_range_self j p)) (i w)
      (LinearMap.mem_range_self i w)
  -- `i W` is nondegenerate, so `V = i W ⊕ (i W)ᗮ = i W ⊕ j (H^r ⊥ ⟨a⟩)`.
  have hsep : (HV.form.domRestrict₁₂ (LinearMap.range i) (LinearMap.range i)).SeparatingLeft := by
    rintro ⟨_, w, rfl⟩ hw
    have : w = 0 := HW.separatingLeft w fun w' ↦ by
      have := hw ⟨i w', w', rfl⟩
      rwa [LinearMap.domRestrict₁₂_apply, hmap] at this
    simp [this]
  -- Transport the standard frame along `W ⊥ (H^r ⊥ ⟨a⟩) ≅ V`, `(w, p) ↦ i w + j p`.
  let ψ : IsometryEquiv (HW.prod (relevantComplement K σ r a ha hu)) HV :=
    IsometryEquiv.ofSurjective _ (form_coprod_apply hmap hj hij) (by
      rw [← LinearMap.range_eq_top, LinearMap.range_coprod, hjC]
      exact (HV.isCompl_orthogonalBilin hsep).sup_eq_top)
  exact ⟨(RelevantFrame.standard HW r a ha hu).map (IsometryEquiv.refl HW) ψ fun w ↦ by simp [ψ]⟩

/-- Over a field, for finite-dimensional `W`, a relevant pair is exactly an embedding with a
frame. -/
theorem isRelevantPair_iff_nonempty_relevantFrame [FiniteDimensional K W] :
    IsRelevantPair HW HV i r ↔ Nonempty (RelevantFrame HW HV i r) :=
  ⟨IsRelevantPair.nonempty_relevantFrame, fun ⟨f⟩ ↦ f.isRelevantPair⟩

/-- **The rank of a relevant pair.** Over a field, if `(W, V)` is a relevant pair of codimension
`2 r + 1` with `W` finite-dimensional, then `dim V = dim W + 2 r + 1`. -/
theorem IsRelevantPair.finrank_eq [FiniteDimensional K W] (h : IsRelevantPair HW HV i r) :
    finrank K V = finrank K W + 2 * r + 1 :=
  h.nonempty_relevantFrame.some.finrank_eq

end Field

end SignedHermitianSpace

end TauCeti
