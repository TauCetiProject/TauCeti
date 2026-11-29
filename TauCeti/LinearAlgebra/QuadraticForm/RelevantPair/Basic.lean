/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic.Basic
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthogonal relevant pairs and framed complements

Given quadratic spaces `(W, Q_W)` and `(V, Q_V)` over a field `K` of characteristic not two, a
*relevant pair* of hyperbolic index `j` consists of an isometric embedding `Q_W →qᵢ Q_V` with
nondegenerate domain whose orthogonal complement `W^⊥` is isometric to `H^j ⊥ ⟨c⟩` for some
nonzero scalar `c ∈ Kˣ`, where `H^j` is the orthogonal sum of `j` hyperbolic planes. A *framed*
orthogonal relevant pair equips this datum with a chosen scalar `c` and an explicit isometric
equivalence `W^⊥ ≃qᵢ H^j ⊥ ⟨c⟩`, distinguishing an anisotropic line generator.

When `W` is finite-dimensional, nondegeneracy of `W` yields the orthogonal decomposition
`V ≃qᵢ W ⊥ W^⊥`, so `V` is itself finite-dimensional and nondegenerate of dimension
`dim W + 2j + 1`.

## Main definitions

* `TauCeti.OrthogonalRelevantPair Q_W Q_V j`: an isometric embedding `Q_W →qᵢ Q_V` with
  nondegenerate domain whose orthogonal complement is isometric to `H^j ⊥ ⟨c⟩`.
* `TauCeti.FramedOrthogonalRelevantPair Q_W Q_V j`: an orthogonal relevant pair equipped with a
  chosen unit `lineCoeff : Kˣ` and an explicit framing `W^⊥ ≃qᵢ H^j ⊥ ⟨lineCoeff⟩`.
* `TauCeti.OrthogonalRelevantPair.ambientIsometryEquiv`: the orthogonal splitting
  `Q_W ⊥ Q_V|_{W^⊥} ≃qᵢ Q_V`.

## Main results

* `TauCeti.OrthogonalRelevantPair.finrank_eq`, `TauCeti.OrthogonalRelevantPair.odd_codimension`:
  the ambient dimension satisfies `dim V = dim W + 2j + 1`, so `dim V - dim W` is odd.

## References

* D. Jiang and L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 and §2.4.
* W. T. Gan, B. H. Gross, and D. Prasad, *Symplectic local root numbers, central critical
  `L` values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §2 and §12.
-/

public section

open Module QuadraticMap QuadraticForm TauCeti.QuadraticMap

namespace TauCeti

/-! ### Orthogonal relevant pairs and framed complements -/

/-- An unframed *orthogonal relevant pair* of hyperbolic index `j` from `(W, Q_W)` to `(V, Q_V)`:
an isometric embedding `embed : Q_W →qᵢ Q_V` with nondegenerate domain `Q_W` whose orthogonal
complement in `V` is isometric to `H^j ⊥ ⟨c⟩` for some nonzero scalar `c`. -/
@[ext]
structure OrthogonalRelevantPair {K : Type*} [Field K] [Invertible (2 : K)]
    {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (Q_W : QuadraticForm K W) (Q_V : QuadraticForm K V) (j : ℕ) where
  /-- The underlying isometric embedding `Q_W →qᵢ Q_V`. -/
  embed : Q_W →qᵢ Q_V
  /-- Nondegeneracy of the domain quadratic form `Q_W`. -/
  nondegenerate_domain : Q_W.Nondegenerate
  /-- Existence of an anisotropic scalar `c` framing the orthogonal complement as
  `H^j ⊥ ⟨c⟩`. -/
  exists_complement :
    ∃ c : Kˣ, Nonempty ((Q_V.restrict
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin
        (LinearMap.range embed.toLinearMap))).IsometryEquiv
      ((hyperbolicSum K j).prod ((c : K) • QuadraticMap.sq)))

/-- A *framed orthogonal relevant pair* of hyperbolic index `j` from `(W, Q_W)` to `(V, Q_V)`:
an isometric embedding `embed : Q_W →qᵢ Q_V` with nondegenerate domain, together with a chosen
unit `lineCoeff : Kˣ` and an explicit isometric equivalence from `W^⊥` onto
`H^j ⊥ ⟨lineCoeff⟩`. -/
structure FramedOrthogonalRelevantPair {K : Type*} [Field K] [Invertible (2 : K)]
    {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (Q_W : QuadraticForm K W) (Q_V : QuadraticForm K V) (j : ℕ) where
  /-- The underlying isometric embedding `Q_W →qᵢ Q_V`. -/
  embed : Q_W →qᵢ Q_V
  /-- Nondegeneracy of the domain quadratic form `Q_W`. -/
  nondegenerate_domain : Q_W.Nondegenerate
  /-- The quadratic value of the distinguished anisotropic line generator in `W^⊥`. -/
  lineCoeff : Kˣ
  /-- The explicit framing isomorphism `W^⊥ ≃qᵢ H^j ⊥ ⟨lineCoeff⟩`. -/
  complementEquiv :
    (Q_V.restrict
      (LinearMap.BilinForm.orthogonal Q_V.polarBilin
        (LinearMap.range embed.toLinearMap))).IsometryEquiv
      ((hyperbolicSum K j).prod ((lineCoeff : K) • QuadraticMap.sq))

namespace FramedOrthogonalRelevantPair

section Forget

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}

/-- Forget the framing of a framed orthogonal relevant pair, keeping only the isometric embedding
and the odd-dimensional hyperbolic-plus-line complement condition. -/
def toOrthogonalRelevantPair (F : FramedOrthogonalRelevantPair Q_W Q_V j) :
    OrthogonalRelevantPair Q_W Q_V j where
  embed := F.embed
  nondegenerate_domain := F.nondegenerate_domain
  exists_complement := ⟨F.lineCoeff, ⟨F.complementEquiv⟩⟩

/-- Forgetting the framing preserves the underlying isometric embedding. -/
@[simp]
theorem toOrthogonalRelevantPair_embed (F : FramedOrthogonalRelevantPair Q_W Q_V j) :
    F.toOrthogonalRelevantPair.embed = F.embed :=
  (rfl)

/-- Two framed relevant pairs are equal if they share the same isometric embedding and their inverse
framing maps agree in `V`. (The scalar `lineCoeff` is then forced by the quadratic value at
`(0, 1)`.) -/
@[ext (iff := false)]
theorem ext {F₁ F₂ : FramedOrthogonalRelevantPair Q_W Q_V j}
    (hembed : F₁.embed = F₂.embed)
    (hframe : ∀ y : (Fin j → Fin 2 → K) × K,
      (F₁.complementEquiv.symm y : V) = (F₂.complementEquiv.symm y : V)) :
    F₁ = F₂ := by
  have hcVal : (F₁.lineCoeff : K) = (F₂.lineCoeff : K) := by
    have h1 := F₁.complementEquiv.symm.map_app (0, (1 : K))
    have h2 := F₂.complementEquiv.symm.map_app (0, (1 : K))
    rw [QuadraticMap.restrict_apply, hframe (0, 1)] at h1
    rw [QuadraticMap.restrict_apply] at h2
    have h1' : Q_V (F₂.complementEquiv.symm (0, (1 : K)) : V) = F₁.lineCoeff := by
      simpa using h1
    have h2' : Q_V (F₂.complementEquiv.symm (0, (1 : K)) : V) = F₂.lineCoeff := by
      simpa using h2
    exact h1'.symm.trans h2'
  have hc : F₁.lineCoeff = F₂.lineCoeff := Units.ext hcVal
  rcases F₁ with ⟨embed₁, hnd₁, c₁, f₁⟩
  rcases F₂ with ⟨embed₂, hnd₂, c₂, f₂⟩
  dsimp at hembed hc
  subst hembed hc
  congr 1
  rw [← f₁.symm_symm, ← f₂.symm_symm]
  congr 1
  exact DFunLike.ext _ _ fun y ↦ Subtype.ext (hframe y)

end Forget

end FramedOrthogonalRelevantPair

/-! ### Orthogonal complement geometry and ambient splitting -/

namespace OrthogonalRelevantPair

section Basic

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}
  (P : OrthogonalRelevantPair Q_W Q_V j)

/-- The polar orthogonal complement `W^⊥` of the embedded subspace in `V`. -/
abbrev orthogonal : Submodule K V :=
  LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range P.embed.toLinearMap)

/-- A vector lies in `W^⊥` if and only if its polar pairing with every `P.embed w` vanishes. -/
theorem mem_orthogonal_iff {v : V} :
    v ∈ P.orthogonal ↔ ∀ w : W, polar Q_V (P.embed w) v = 0 := by
  simp [orthogonal, LinearMap.BilinForm.mem_orthogonal_iff]

/-- The underlying isometric embedding of a relevant pair is injective. -/
theorem embed_injective : Function.Injective P.embed :=
  P.embed.injective_of_radical_eq_bot P.nondegenerate_domain.radical_eq_bot

/-- The restriction of `Q_V` to the image of `embed` is nondegenerate. -/
theorem nondegenerate_restrict_range :
    (Q_V.restrict (LinearMap.range P.embed.toLinearMap)).Nondegenerate :=
  (P.embed.equivRestrictRange P.embed_injective).nondegenerate_iff.mp P.nondegenerate_domain

/-- The orthogonal complement `W^⊥` is finite-dimensional. -/
theorem finiteDimensional_orthogonal : FiniteDimensional K P.orthogonal := by
  obtain ⟨c, ⟨e⟩⟩ := P.exists_complement
  exact Module.Finite.equiv e.toLinearEquiv.symm

/-- The restriction of `Q_V` to `W^⊥` is nondegenerate. -/
theorem nondegenerate_restrict_orthogonal : (Q_V.restrict P.orthogonal).Nondegenerate := by
  obtain ⟨c, ⟨e⟩⟩ := P.exists_complement
  exact e.nondegenerate_iff.mpr
    ((nondegenerate_hyperbolicSum j).prod (QuadraticMap.nondegenerate_smul_sq c.ne_zero))

include P in
/-- The ambient quadratic form `Q_V` of a relevant pair is nondegenerate. -/
theorem nondegenerate_codomain : Q_V.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hker : ∀ y : V, polar Q_V v y = 0 := fun y ↦ by
    simpa only [LinearMap.mem_ker, polarBilin_apply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp (Q_V.radical_le_ker_polarBilin hv)) y
  have hvorth : v ∈ P.orthogonal :=
    P.mem_orthogonal_iff.mpr fun w ↦ by
      rw [QuadraticMap.polar_comm]
      exact hker (P.embed w)
  rw [QuadraticMap.mem_radical_iff'] at hv
  have hvrad : (⟨v, hvorth⟩ : P.orthogonal) ∈ (Q_V.restrict P.orthogonal).radical :=
    QuadraticMap.mem_radical_iff'.mpr ⟨hv.1, fun u ↦ hv.2 u⟩
  exact congrArg Subtype.val <|
    P.nondegenerate_restrict_orthogonal.radical_eq_bot ▸ hvrad

/-- The dimension of the orthogonal complement `W^⊥` is `2j + 1`. -/
theorem finrank_orthogonal : Module.finrank K P.orthogonal = 2 * j + 1 := by
  obtain ⟨c, ⟨e⟩⟩ := P.exists_complement
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self]
  simp
  ring

end Basic

section Splitting

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}
  (P : OrthogonalRelevantPair Q_W Q_V j)

/-- For a finite-dimensional domain `W`, `range embed` and `W^⊥` are complementary in `V`. -/
theorem isCompl_orthogonal : IsCompl (LinearMap.range P.embed.toLinearMap) P.orthogonal :=
  P.embed.isCompl_orthogonal_range P.nondegenerate_domain

/-- The orthogonal splitting `Q_W ⊥ Q_V|_{W^⊥} ≃qᵢ Q_V` determined by a relevant pair. -/
noncomputable def ambientIsometryEquiv :
    (Q_W.prod (Q_V.restrict P.orthogonal)).IsometryEquiv Q_V :=
  P.embed.prodOrthogonalEquiv P.nondegenerate_domain

/-- Evaluating the ambient splitting adds the embedded first component and the orthogonal second
component. -/
@[simp]
theorem ambientIsometryEquiv_apply (x : W × P.orthogonal) :
    P.ambientIsometryEquiv x = P.embed x.1 + x.2 :=
  P.embed.prodOrthogonalEquiv_apply P.nondegenerate_domain x

/-- The inverse ambient splitting maps `P.embed w` to `(w, 0)`. -/
@[simp]
theorem ambientIsometryEquiv_symm_apply_embed (w : W) :
    P.ambientIsometryEquiv.symm (P.embed w) = (w, 0) :=
  P.embed.prodOrthogonalEquiv_symm_apply P.nondegenerate_domain w

/-- The inverse ambient splitting maps an orthogonal vector `u` to `(0, u)`. -/
@[simp]
theorem ambientIsometryEquiv_symm_apply_orthogonal (u : P.orthogonal) :
    P.ambientIsometryEquiv.symm u = (0, u) :=
  P.embed.prodOrthogonalEquiv_symm_apply_orthogonal P.nondegenerate_domain u

include P in
/-- The ambient space `V` of a relevant pair with finite-dimensional domain `W` is
finite-dimensional. -/
theorem finiteDimensional_codomain : FiniteDimensional K V := by
  have := P.finiteDimensional_orthogonal
  exact Module.Finite.equiv P.ambientIsometryEquiv.toLinearEquiv

include P in
/-- The ambient dimension satisfies `dim V = dim W + 2j + 1`. -/
theorem finrank_eq :
    Module.finrank K V = Module.finrank K W + 2 * j + 1 := by
  have := P.finiteDimensional_orthogonal
  rw [← P.ambientIsometryEquiv.toLinearEquiv.finrank_eq, Module.finrank_prod,
    P.finrank_orthogonal, add_assoc]

include P in
/-- The codimension `dim V - dim W` of a relevant pair is odd. -/
theorem odd_codimension : Odd (Module.finrank K V - Module.finrank K W) := by
  rw [P.finrank_eq, add_assoc, Nat.add_sub_cancel_left]
  exact ⟨j, rfl⟩

include P in
/-- The ambient form `Q_V` is isometric to `Q_W ⊥ H^j ⊥ ⟨c⟩` for some nonzero scalar `c`. -/
theorem exists_equivalent_prod :
    ∃ c : Kˣ,
      Q_V.Equivalent (Q_W.prod ((hyperbolicSum K j).prod ((c : K) • QuadraticMap.sq))) := by
  obtain ⟨c, ⟨e⟩⟩ := P.exists_complement
  exact ⟨c, ⟨P.ambientIsometryEquiv.symm.trans ((IsometryEquiv.refl Q_W).prod e)⟩⟩

end Splitting

end OrthogonalRelevantPair

/-! ### Framing accessors -/

namespace FramedOrthogonalRelevantPair

section Basic

variable {K : Type*} [Field K] [Invertible (2 : K)]
  {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V} {j : ℕ}
  (F : FramedOrthogonalRelevantPair Q_W Q_V j)

/-- The polar orthogonal complement `W^⊥` of a framed relevant pair. -/
abbrev orthogonal : Submodule K V := F.toOrthogonalRelevantPair.orthogonal

/-- Forgetting the framing preserves the orthogonal complement `W^⊥`. -/
@[simp]
theorem toOrthogonalRelevantPair_orthogonal :
    F.toOrthogonalRelevantPair.orthogonal =
      LinearMap.BilinForm.orthogonal Q_V.polarBilin (LinearMap.range F.embed.toLinearMap) :=
  (rfl)

/-- The distinguished anisotropic vector in `W^⊥` corresponding to `(0, 1)` under the framing. -/
noncomputable def lineVector : V := (F.complementEquiv.symm (0, 1) : V)

/-- Unfolding lemma for `lineVector`. -/
theorem lineVector_def : F.lineVector = (F.complementEquiv.symm (0, 1) : V) := by
  rfl

/-- The distinguished line generator `F.lineVector` lies in `W^⊥`. -/
theorem lineVector_mem_orthogonal : F.lineVector ∈ F.orthogonal :=
  (F.complementEquiv.symm (0, 1)).property

/-- The quadratic value of `F.lineVector` is the unit `F.lineCoeff`. -/
@[simp]
theorem apply_lineVector : Q_V F.lineVector = F.lineCoeff := by
  have h := F.complementEquiv.symm.map_app (0, (1 : K))
  rw [QuadraticMap.restrict_apply] at h
  simpa [lineVector] using h

/-- The distinguished line generator `F.lineVector` is anisotropic (`Q_V F.lineVector ≠ 0`). -/
theorem apply_lineVector_ne_zero : Q_V F.lineVector ≠ 0 := by
  rw [F.apply_lineVector]
  exact F.lineCoeff.ne_zero

/-- The distinguished line generator `F.lineVector` is nonzero. -/
theorem lineVector_ne_zero : F.lineVector ≠ 0 :=
  fun h ↦ F.apply_lineVector_ne_zero (by rw [h, map_zero])

/-- The isometric embedding of the split hyperbolic space `H^j` into `V` provided by the
framing. -/
noncomputable def hyperbolicMap : hyperbolicSum K j →qᵢ Q_V where
  toLinearMap :=
    (LinearMap.BilinForm.orthogonal Q_V.polarBilin
        (LinearMap.range F.embed.toLinearMap)).subtype.comp
      (F.complementEquiv.symm.toLinearMap.comp (LinearMap.inl K (Fin j → Fin 2 → K) K))
  map_app' x := by
    have h := F.complementEquiv.symm.map_app (x, (0 : K))
    rw [QuadraticMap.restrict_apply] at h
    simpa [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.inl_apply,
      LinearEquiv.coe_coe, IsometryEquiv.coe_toLinearEquiv] using h

/-- Evaluating `F.hyperbolicMap` at `x` recovers the ambient image of `(x, 0)` under
`F.complementEquiv.symm`. -/
theorem hyperbolicMap_apply (x : Fin j → Fin 2 → K) :
    F.hyperbolicMap x = (F.complementEquiv.symm (x, 0) : V) :=
  (rfl)

/-- Every vector in the framed hyperbolic summand lies in `W^⊥`. -/
theorem hyperbolicMap_mem_orthogonal (x : Fin j → Fin 2 → K) :
    F.hyperbolicMap x ∈ F.orthogonal :=
  (F.complementEquiv.symm (x, 0)).property

/-- Vectors in the framed hyperbolic summand are orthogonal to the distinguished line generator. -/
@[simp]
theorem polar_hyperbolicMap_lineVector (x : Fin j → Fin 2 → K) :
    polar Q_V (F.hyperbolicMap x) F.lineVector = 0 := by
  rw [F.hyperbolicMap_apply, F.lineVector_def,
    ← QuadraticMap.polar_restrict Q_V (LinearMap.BilinForm.orthogonal Q_V.polarBilin
      (LinearMap.range F.embed.toLinearMap)),
    F.complementEquiv.symm.polar_apply]
  exact (QuadraticMap.IsOrtho.inl_inr x (1 : K)).polar_eq_zero

/-- The ambient isometric decomposition `Q_W ⊥ H^j ⊥ ⟨lineCoeff⟩ ≃qᵢ Q_V` of a framed
pair. -/
noncomputable def ambientIsometryEquiv [FiniteDimensional K W] :
    (Q_W.prod
        ((hyperbolicSum K j).prod ((F.lineCoeff : K) • QuadraticMap.sq))).IsometryEquiv
      Q_V :=
  ((IsometryEquiv.refl Q_W).prod F.complementEquiv.symm).trans
    F.toOrthogonalRelevantPair.ambientIsometryEquiv

/-- Evaluating the framed ambient splitting decomposes `(w, y)` into `F.embed w` plus the inverse
framing at `y`. -/
@[simp]
theorem ambientIsometryEquiv_apply [FiniteDimensional K W]
    (x : W × (Fin j → Fin 2 → K) × K) :
    F.ambientIsometryEquiv x = F.embed x.1 + (F.complementEquiv.symm x.2 : V) := by
  dsimp only [ambientIsometryEquiv]
  exact F.toOrthogonalRelevantPair.ambientIsometryEquiv_apply (x.1, F.complementEquiv.symm x.2)

/-- The inverse framed ambient splitting maps `F.embed w` to `(w, (0, 0))`. -/
@[simp]
theorem ambientIsometryEquiv_symm_apply_embed [FiniteDimensional K W] (w : W) :
    F.ambientIsometryEquiv.symm (F.embed w) = (w, (0, 0)) :=
  F.ambientIsometryEquiv.symm_apply_eq.mpr (by simp)

/-- The inverse framed ambient splitting maps `F.lineVector` to `(0, (0, 1))`. -/
@[simp]
theorem ambientIsometryEquiv_symm_apply_lineVector [FiniteDimensional K W] :
    F.ambientIsometryEquiv.symm F.lineVector = (0, (0, 1)) :=
  F.ambientIsometryEquiv.symm_apply_eq.mpr (by simp [lineVector])

end Basic

end FramedOrthogonalRelevantPair

end TauCeti
