/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Basic

/-!
# The real complexes of a real Dolbeault complex

A real Dolbeault complex `A` carries three families of real cochain complexes, all with
differential the total differential `d = ∂ + ∂bar`:

* the complex `A` itself, with term `Aⁿ` the sum of the types `(r, s)` with `r + s = n`, viewed
  as a real vector space;
* for each integer `p`, its twisted real part `A_ℝ(p) = (2πi)ᵖ A_ℝ`, with term
  `Aⁿ ∩ A_ℝ(p)`, where `A_ℝ(p)` is the real twist `TauCeti.Hodge.Conjugation.twist`;
* for each integer `p`, the `p`-th step `FᵖA` of its Hodge filtration, with term the sum of the
  types `(r, s)` with `r + s = n` and `p ≤ r`.

The real Deligne cone of `A` in twist `p` is the homotopy fibre of the map
`A_ℝ(p) ⊕ FᵖA → A`, `(r, f) ↦ f - r`, between these complexes.

All three are instances of `TauCeti.Hodge.DolbeaultComplex.realSubcomplex`: the real cochain
complex whose terms are a family of real subspaces of `A` stable under `d`. Its terms are the
subspaces themselves, so their elements are vectors of `A`, and a real-linear map commuting with
the total differentials and carrying one family into another induces a map of these complexes
(`TauCeti.Hodge.DolbeaultComplex.realSubcomplexMap`); for a morphism of real Dolbeault complexes
this is `TauCeti.Hodge.DolbeaultComplex.Hom.realSubcomplexMap`. The inclusions `A_ℝ(p) ⟶ A` and
`FᵖA ⟶ A` are the maps induced by the identity.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.realSubcomplex`: the real cochain complex of a family of real
  subspaces stable under the total differential.
* `TauCeti.Hodge.DolbeaultComplex.realSubcomplexMap`: the map of such complexes induced by a
  real-linear map commuting with the total differentials.
* `TauCeti.Hodge.DolbeaultComplex.Hom.realSubcomplexMap`: the map of such complexes induced by a
  morphism of real Dolbeault complexes.
* `TauCeti.Hodge.DolbeaultComplex.totalComplex`: the complex `A`.
* `TauCeti.Hodge.DolbeaultComplex.twistComplex`: the twisted real part `A_ℝ(p)`.
* `TauCeti.Hodge.DolbeaultComplex.hodgeFiltrationComplex`: the Hodge filtration step `FᵖA`.
* `TauCeti.Hodge.DolbeaultComplex.twistToTotal`,
  `TauCeti.Hodge.DolbeaultComplex.hodgeFiltrationToTotal`: their inclusions into `A`.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  (X : DolbeaultComplex 𝒜)

/-! ### Real subcomplexes -/

/-- The real cochain complex whose term in degree `n` is a real subspace `P n` of `A`, for a
family stable under the total differential, with differential the restriction of `d`.

The body is exposed so that the terms of the complex are the real subspaces `P n` of `A` and
their elements are vectors of `A`. -/
@[expose]
noncomputable def realSubcomplex (P : ℤ → Submodule ℝ A)
    (hP : ∀ n x, x ∈ P n → X.d x ∈ P (n + 1)) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℝ (P n))
    (fun n ↦ ModuleCat.ofHom (LinearMap.restrict (p := P n) (q := P (n + 1))
      (X.d.restrictScalars ℝ) (hP n)))
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (X.d_d x.val))

variable {P : ℤ → Submodule ℝ A} {hP : ∀ n x, x ∈ P n → X.d x ∈ P (n + 1)}

/-- The term in degree `n` of a real subcomplex is the subspace `P n`. -/
@[simp]
theorem realSubcomplex_X (n : ℤ) : (X.realSubcomplex P hP).X n = ModuleCat.of ℝ (P n) :=
  (rfl)

/-- The differential of a real subcomplex between degrees `n` and `m = n + 1` is the total
differential. -/
@[simp]
theorem realSubcomplex_d_apply {n m : ℤ} (h : n + 1 = m) (x : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ P m)) ((X.realSubcomplex P hP).d n m x) =
      X.d (Subtype.val (p := (· ∈ P n)) x) := by
  subst h
  simp only [realSubcomplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  -- The terms of `CochainComplex.of` are only definitionally the subtypes `P n`, so
  -- `LinearMap.coe_restrict_apply` cannot be rewritten here and is applied up to that unfolding.
  exact LinearMap.coe_restrict_apply _ x

/-- The zero of a term of a real subcomplex is the zero vector. -/
@[simp]
theorem realSubcomplex_coe_zero {n : ℤ} :
    Subtype.val (p := (· ∈ P n)) (0 : (X.realSubcomplex P hP).X n) = 0 :=
  (rfl)

/-- Addition in a term of a real subcomplex is addition of vectors. -/
@[simp]
theorem realSubcomplex_coe_add {n : ℤ} (x y : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ P n)) (x + y) =
      Subtype.val (p := (· ∈ P n)) x + Subtype.val (p := (· ∈ P n)) y :=
  (rfl)

/-- Negation in a term of a real subcomplex is negation of vectors. -/
@[simp]
theorem realSubcomplex_coe_neg {n : ℤ} (x : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ P n)) (-x) = -Subtype.val (p := (· ∈ P n)) x :=
  (rfl)

/-- Subtraction in a term of a real subcomplex is subtraction of vectors. -/
@[simp]
theorem realSubcomplex_coe_sub {n : ℤ} (x y : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ P n)) (x - y) =
      Subtype.val (p := (· ∈ P n)) x - Subtype.val (p := (· ∈ P n)) y :=
  (rfl)

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ} {Q : ℤ → Submodule ℝ B} {hQ : ∀ n x, x ∈ Q n → Y.d x ∈ Q (n + 1)}
  {C : Type u} [AddCommGroup C] [Module ℂ C] {𝒞 : ℤ × ℤ → Submodule ℂ C}
  {Z : DolbeaultComplex 𝒞} {R : ℤ → Submodule ℝ C} {hR : ∀ n x, x ∈ R n → Z.d x ∈ R (n + 1)}

variable {X}

/-- The map of real subcomplexes induced by a real-linear map `φ : A → B` which commutes with the
total differentials and carries each subspace `P n` into `Q n`: in each degree, the restriction of
`φ`. -/
noncomputable def realSubcomplexMap (φ : A →ₗ[ℝ] B) (hφ : ∀ x, φ (X.d x) = Y.d (φ x))
    (hφPQ : ∀ n x, x ∈ P n → φ x ∈ Q n) : X.realSubcomplex P hP ⟶ Y.realSubcomplex Q hQ :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (LinearMap.restrict (p := P n) (q := Q n) φ (hφPQ n)))
    fun n ↦ by
      ext x
      simp only [realSubcomplex, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      exact Subtype.ext (hφ x.val)

/-- In each degree, the map of real subcomplexes induced by a real-linear map is the map. -/
@[simp]
theorem realSubcomplexMap_f_apply (φ : A →ₗ[ℝ] B) (hφ : ∀ x, φ (X.d x) = Y.d (φ x))
    (hφPQ : ∀ n x, x ∈ P n → φ x ∈ Q n) (n : ℤ) (x : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ Q n)) ((realSubcomplexMap (hQ := hQ) φ hφ hφPQ).f n x) =
      φ (Subtype.val (p := (· ∈ P n)) x) :=
  (rfl)

variable (X) in
/-- The identity map induces the identity of a real subcomplex. -/
@[simp]
theorem realSubcomplexMap_id :
    realSubcomplexMap (hP := hP) (hQ := hP) LinearMap.id (fun _ ↦ rfl) (fun _ _ hx ↦ hx) =
      𝟙 (X.realSubcomplex P hP) := by
  ext n x
  exact Subtype.ext (by simp)

/-- The maps of real subcomplexes induced by two real-linear maps compose to the map induced by
their composite. -/
@[reassoc (attr := simp)]
theorem realSubcomplexMap_comp_realSubcomplexMap (φ : A →ₗ[ℝ] B) (ψ : B →ₗ[ℝ] C)
    (hφ : ∀ x, φ (X.d x) = Y.d (φ x)) (hψ : ∀ y, ψ (Y.d y) = Z.d (ψ y))
    (hφPQ : ∀ n x, x ∈ P n → φ x ∈ Q n) (hψQR : ∀ n y, y ∈ Q n → ψ y ∈ R n) :
    realSubcomplexMap (hP := hP) (hQ := hQ) φ hφ hφPQ ≫ realSubcomplexMap (hQ := hR) ψ hψ hψQR =
      realSubcomplexMap (ψ ∘ₗ φ) (fun x ↦ by simp only [LinearMap.comp_apply, hφ, hψ])
        fun n x hx ↦ hψQR n _ (hφPQ n x hx) := by
  ext n x
  exact Subtype.ext (by simp)

/-- The map of real subcomplexes induced by a morphism of real Dolbeault complexes carrying each
subspace `P n` into `Q n`: in each degree, the restriction of the underlying linear map. -/
noncomputable def Hom.realSubcomplexMap (f : Hom X Y) (hf : ∀ n x, x ∈ P n → f x ∈ Q n) :
    X.realSubcomplex P hP ⟶ Y.realSubcomplex Q hQ :=
  DolbeaultComplex.realSubcomplexMap (f.toLinearMap.restrictScalars ℝ) f.map_d hf

/-- In each degree, the map of real subcomplexes induced by a morphism is the morphism. -/
@[simp]
theorem Hom.realSubcomplexMap_f_apply (f : Hom X Y) (hf : ∀ n x, x ∈ P n → f x ∈ Q n) (n : ℤ)
    (x : (X.realSubcomplex P hP).X n) :
    Subtype.val (p := (· ∈ Q n)) ((f.realSubcomplexMap (hQ := hQ) hf).f n x) =
      f (Subtype.val (p := (· ∈ P n)) x) :=
  (rfl)

variable (X) in
/-- The identity morphism induces the identity of a real subcomplex. -/
@[simp]
theorem Hom.realSubcomplexMap_id :
    (Hom.id X).realSubcomplexMap (hP := hP) (hQ := hP) (fun _ _ hx ↦ by rwa [Hom.id_apply]) =
      𝟙 (X.realSubcomplex P hP) := by
  simp only [Hom.realSubcomplexMap, Hom.id_toLinearMap, LinearMap.restrictScalars_id,
    DolbeaultComplex.realSubcomplexMap_id]

/-- The maps of real subcomplexes induced by two morphisms compose to the map induced by their
composite. -/
@[reassoc (attr := simp)]
theorem Hom.realSubcomplexMap_comp_realSubcomplexMap (f : Hom X Y) (g : Hom Y Z)
    (hf : ∀ n x, x ∈ P n → f x ∈ Q n) (hg : ∀ n x, x ∈ Q n → g x ∈ R n) :
    f.realSubcomplexMap (hP := hP) (hQ := hQ) hf ≫ g.realSubcomplexMap (hQ := hR) hg =
      (g.comp f).realSubcomplexMap fun n x hx ↦ by
        rw [Hom.comp_apply]
        exact hg n _ (hf n x hx) :=
  (DolbeaultComplex.realSubcomplexMap_comp_realSubcomplexMap (f.toLinearMap.restrictScalars ℝ)
    (g.toLinearMap.restrictScalars ℝ) f.map_d g.map_d hf hg).trans <| by
    simp only [Hom.realSubcomplexMap, Hom.comp_toLinearMap, LinearMap.restrictScalars_comp]

end Hom

/-! ### The three real complexes -/

variable (𝒜) in
/-- The term `Aⁿ` of a real Dolbeault complex: the sum of the types `(r, s)` with `r + s = n`, as
a real subspace. -/
def totalPiece (n : ℤ) : Submodule ℝ A :=
  (⨆ i : {i : ℤ × ℤ | i.1 + i.2 = n}, 𝒜 i).restrictScalars ℝ

/-- The term `Aⁿ ∩ A_ℝ(p)` of the twisted real part `A_ℝ(p)` of a real Dolbeault complex. -/
def twistPiece (p n : ℤ) : Submodule ℝ A :=
  totalPiece 𝒜 n ⊓ X.conj.twist p

variable (𝒜) in
/-- The term of the Hodge filtration step `FᵖA` in degree `n`: the sum of the types `(r, s)` with
`r + s = n` and `p ≤ r`, as a real subspace. -/
def hodgeFiltrationPiece (p n : ℤ) : Submodule ℝ A :=
  (⨆ i : {i : ℤ × ℤ | i.1 + i.2 = n ∧ p ≤ i.1}, 𝒜 i).restrictScalars ℝ

/-- A vector lies in `Aⁿ` if it is a sum of vectors of types `(r, s)` with `r + s = n`. -/
theorem mem_totalPiece {n : ℤ} {x : A} :
    x ∈ totalPiece 𝒜 n ↔ x ∈ ⨆ i : {i : ℤ × ℤ | i.1 + i.2 = n}, 𝒜 i :=
  Iff.rfl

/-- A vector of type `(r, s)` lies in `A^{r+s}`. -/
theorem mem_totalPiece_of_mem {r s : ℤ} {x : A} (hx : x ∈ 𝒜 (r, s)) :
    x ∈ totalPiece 𝒜 (r + s) :=
  Submodule.mem_iSup_of_mem (⟨(r, s), rfl⟩ : {i : ℤ × ℤ | i.1 + i.2 = r + s}) hx

variable {X} in
/-- A vector lies in `Aⁿ ∩ A_ℝ(p)` if it lies in `Aⁿ` and in the real twist `A_ℝ(p)`. -/
theorem mem_twistPiece {p n : ℤ} {x : A} :
    x ∈ X.twistPiece p n ↔ x ∈ totalPiece 𝒜 n ∧ x ∈ X.conj.twist p :=
  Iff.rfl

/-- The projection to a real twist preserves `Aⁿ`. -/
theorem twistProj_mem_totalPiece (p : ℤ) {n : ℤ} {x : A} (hx : x ∈ totalPiece 𝒜 n) :
    X.conj.twistProj p x ∈ totalPiece 𝒜 n :=
  mem_totalPiece.2 (X.twistProj_mem_iSup (S := {i | i.1 + i.2 = n})
    (fun i hi ↦ (add_comm i.2 i.1).trans hi) p (mem_totalPiece.1 hx))

/-- A vector lies in the degree `n` term of `FᵖA` if it is a sum of vectors of types `(r, s)`
with `r + s = n` and `p ≤ r`. -/
theorem mem_hodgeFiltrationPiece {p n : ℤ} {x : A} :
    x ∈ hodgeFiltrationPiece 𝒜 p n ↔ x ∈ ⨆ i : {i : ℤ × ℤ | i.1 + i.2 = n ∧ p ≤ i.1}, 𝒜 i :=
  Iff.rfl

/-- The degree `n` term of `FᵖA` lies in `Aⁿ`. -/
theorem hodgeFiltrationPiece_le_totalPiece (p n : ℤ) :
    hodgeFiltrationPiece 𝒜 p n ≤ totalPiece 𝒜 n :=
  fun _ hx ↦ TauCeti.DirectSum.mem_iSup_of_subset (S := {i : ℤ × ℤ | i.1 + i.2 = n ∧ p ≤ i.1})
    (T := {i | i.1 + i.2 = n}) (fun _ hi ↦ hi.1) hx

variable {X}

/-- The total differential carries `Aⁿ` into `Aⁿ⁺¹`. -/
theorem d_mem_totalPiece {n : ℤ} {x : A} (hx : x ∈ totalPiece 𝒜 n) :
    X.d x ∈ totalPiece 𝒜 (n + 1) :=
  X.d_mem_iSup_degree rfl hx

/-- The total differential carries `Aⁿ ∩ A_ℝ(p)` into `Aⁿ⁺¹ ∩ A_ℝ(p)`. -/
theorem d_mem_twistPiece {p n : ℤ} {x : A} (hx : x ∈ X.twistPiece p n) :
    X.d x ∈ X.twistPiece p (n + 1) :=
  ⟨d_mem_totalPiece hx.1, X.conj.map_mem_twist X.conj (conj_d X) hx.2⟩

/-- The total differential preserves the Hodge filtration step `FᵖA`. -/
theorem d_mem_hodgeFiltrationPiece {p n : ℤ} {x : A} (hx : x ∈ hodgeFiltrationPiece 𝒜 p n) :
    X.d x ∈ hodgeFiltrationPiece 𝒜 p (n + 1) :=
  X.d_mem_iSup (fun i hi ↦ by simp only [Set.mem_ofPred_eq] at hi ⊢; omega) hx

variable (X)

/-- The real Dolbeault complex `A` as a real cochain complex, with term `Aⁿ` in degree `n`.

This and the two complexes below are abbreviations, so that the lemmas about
`TauCeti.Hodge.DolbeaultComplex.realSubcomplex` apply to their terms and differentials. -/
noncomputable abbrev totalComplex : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  X.realSubcomplex (totalPiece 𝒜) fun _ _ ↦ d_mem_totalPiece

/-- The twisted real part `A_ℝ(p) = (2πi)ᵖ A_ℝ` of a real Dolbeault complex, with term
`Aⁿ ∩ A_ℝ(p)` in degree `n`. -/
noncomputable abbrev twistComplex (p : ℤ) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  X.realSubcomplex (X.twistPiece p) fun _ _ ↦ d_mem_twistPiece

/-- The `p`-th step `FᵖA` of the Hodge filtration of a real Dolbeault complex, as a real cochain
complex: its term in degree `n` is the sum of the types `(r, s)` with `r + s = n` and `p ≤ r`. -/
noncomputable abbrev hodgeFiltrationComplex (p : ℤ) : CochainComplex (ModuleCat.{u} ℝ) ℤ :=
  X.realSubcomplex (hodgeFiltrationPiece 𝒜 p) fun _ _ ↦ d_mem_hodgeFiltrationPiece

/-- The inclusion `A_ℝ(p) ⟶ A` of the twisted real part. -/
noncomputable def twistToTotal (p : ℤ) : X.twistComplex p ⟶ X.totalComplex :=
  (Hom.id X).realSubcomplexMap fun _ _ hx ↦ by rw [Hom.id_apply]; exact hx.1

/-- The inclusion `FᵖA ⟶ A` of the Hodge filtration step. -/
noncomputable def hodgeFiltrationToTotal (p : ℤ) : X.hodgeFiltrationComplex p ⟶ X.totalComplex :=
  (Hom.id X).realSubcomplexMap fun _ _ hx ↦ by
    rw [Hom.id_apply]
    exact hodgeFiltrationPiece_le_totalPiece p _ hx

/-- In each degree, the inclusion of the twisted real part is the inclusion of vectors. -/
@[simp]
theorem twistToTotal_f_apply (p n : ℤ) (x : (X.twistComplex p).X n) :
    Subtype.val (p := (· ∈ totalPiece 𝒜 n)) ((X.twistToTotal p).f n x) =
      Subtype.val (p := (· ∈ X.twistPiece p n)) x :=
  Hom.id_apply _

/-- In each degree, the inclusion of the Hodge filtration step is the inclusion of vectors. -/
@[simp]
theorem hodgeFiltrationToTotal_f_apply (p n : ℤ) (x : (X.hodgeFiltrationComplex p).X n) :
    Subtype.val (p := (· ∈ totalPiece 𝒜 n)) ((X.hodgeFiltrationToTotal p).f n x) =
      Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n)) x :=
  Hom.id_apply _

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ}
  {C : Type u} [AddCommGroup C] [Module ℂ C] {𝒞 : ℤ × ℤ → Submodule ℂ C}
  {Z : DolbeaultComplex 𝒞}

variable {X}

/-- A morphism of real Dolbeault complexes carries `Aⁿ` into `Bⁿ`. -/
theorem Hom.map_mem_totalPiece (f : Hom X Y) {n : ℤ} {x : A} (hx : x ∈ totalPiece 𝒜 n) :
    f x ∈ totalPiece ℬ n :=
  f.map_mem_iSup hx

/-- A morphism of real Dolbeault complexes carries `Aⁿ ∩ A_ℝ(p)` into `Bⁿ ∩ B_ℝ(p)`. -/
theorem Hom.map_mem_twistPiece (f : Hom X Y) {p n : ℤ} {x : A} (hx : x ∈ X.twistPiece p n) :
    f x ∈ Y.twistPiece p n :=
  ⟨f.map_mem_totalPiece hx.1, X.conj.map_mem_twist Y.conj (fun y ↦ (f.map_conj y).symm) hx.2⟩

/-- A morphism of real Dolbeault complexes preserves the Hodge filtration. -/
theorem Hom.map_mem_hodgeFiltrationPiece (f : Hom X Y) {p n : ℤ} {x : A}
    (hx : x ∈ hodgeFiltrationPiece 𝒜 p n) : f x ∈ hodgeFiltrationPiece ℬ p n :=
  f.map_mem_iSup hx

/-- The map `A ⟶ B` of real cochain complexes underlying a morphism of real Dolbeault
complexes. -/
noncomputable def Hom.totalMap (f : Hom X Y) : X.totalComplex ⟶ Y.totalComplex :=
  f.realSubcomplexMap fun _ _ ↦ f.map_mem_totalPiece

/-- The map `A_ℝ(p) ⟶ B_ℝ(p)` of twisted real parts induced by a morphism of real Dolbeault
complexes. -/
noncomputable def Hom.twistMap (f : Hom X Y) (p : ℤ) : X.twistComplex p ⟶ Y.twistComplex p :=
  f.realSubcomplexMap fun _ _ ↦ f.map_mem_twistPiece

/-- The map `FᵖA ⟶ FᵖB` of Hodge filtration steps induced by a morphism of real Dolbeault
complexes. -/
noncomputable def Hom.hodgeFiltrationMap (f : Hom X Y) (p : ℤ) :
    X.hodgeFiltrationComplex p ⟶ Y.hodgeFiltrationComplex p :=
  f.realSubcomplexMap fun _ _ ↦ f.map_mem_hodgeFiltrationPiece

/-- In each degree, the map `A ⟶ B` induced by a morphism is the morphism. -/
@[simp]
theorem Hom.totalMap_f_apply (f : Hom X Y) (n : ℤ) (x : X.totalComplex.X n) :
    Subtype.val (p := (· ∈ totalPiece ℬ n)) (f.totalMap.f n x) =
      f (Subtype.val (p := (· ∈ totalPiece 𝒜 n)) x) :=
  (rfl)

/-- In each degree, the map of twisted real parts induced by a morphism is the morphism. -/
@[simp]
theorem Hom.twistMap_f_apply (f : Hom X Y) (p n : ℤ) (x : (X.twistComplex p).X n) :
    Subtype.val (p := (· ∈ Y.twistPiece p n)) ((f.twistMap p).f n x) =
      f (Subtype.val (p := (· ∈ X.twistPiece p n)) x) :=
  (rfl)

/-- In each degree, the map of Hodge filtration steps induced by a morphism is the morphism. -/
@[simp]
theorem Hom.hodgeFiltrationMap_f_apply (f : Hom X Y) (p n : ℤ)
    (x : (X.hodgeFiltrationComplex p).X n) :
    Subtype.val (p := (· ∈ hodgeFiltrationPiece ℬ p n)) ((f.hodgeFiltrationMap p).f n x) =
      f (Subtype.val (p := (· ∈ hodgeFiltrationPiece 𝒜 p n)) x) :=
  (rfl)

variable (X) in
/-- The identity morphism induces the identity of `A`. -/
@[simp]
theorem Hom.totalMap_id : (Hom.id X).totalMap = 𝟙 X.totalComplex := by
  ext n x
  exact Subtype.ext (by simp)

/-- The map `A ⟶ C` induced by a composite is the composite of the induced maps. -/
@[reassoc, simp]
theorem Hom.totalMap_comp (g : Hom Y Z) (f : Hom X Y) :
    (g.comp f).totalMap = f.totalMap ≫ g.totalMap := by
  ext n x
  exact Subtype.ext (by simp)

variable (X) in
/-- The identity morphism induces the identity of the twisted real part `A_ℝ(p)`. -/
@[simp]
theorem Hom.twistMap_id (p : ℤ) : (Hom.id X).twistMap p = 𝟙 (X.twistComplex p) := by
  ext n x
  exact Subtype.ext (by simp)

/-- The map of twisted real parts induced by a composite is the composite of the induced maps. -/
@[reassoc, simp]
theorem Hom.twistMap_comp (g : Hom Y Z) (f : Hom X Y) (p : ℤ) :
    (g.comp f).twistMap p = f.twistMap p ≫ g.twistMap p := by
  ext n x
  exact Subtype.ext (by simp)

variable (X) in
/-- The identity morphism induces the identity of the Hodge filtration step `FᵖA`. -/
@[simp]
theorem Hom.hodgeFiltrationMap_id (p : ℤ) :
    (Hom.id X).hodgeFiltrationMap p = 𝟙 (X.hodgeFiltrationComplex p) := by
  ext n x
  exact Subtype.ext (by simp)

/-- The map of Hodge filtration steps induced by a composite is the composite of the induced
maps. -/
@[reassoc, simp]
theorem Hom.hodgeFiltrationMap_comp (g : Hom Y Z) (f : Hom X Y) (p : ℤ) :
    (g.comp f).hodgeFiltrationMap p = f.hodgeFiltrationMap p ≫ g.hodgeFiltrationMap p := by
  ext n x
  exact Subtype.ext (by simp)

/-- The inclusions of the twisted real parts commute with the maps induced by a morphism. -/
@[reassoc (attr := simp)]
theorem Hom.twistMap_comp_twistToTotal (f : Hom X Y) (p : ℤ) :
    f.twistMap p ≫ Y.twistToTotal p = X.twistToTotal p ≫ f.totalMap := by
  ext n x
  exact Subtype.ext (by simp)

/-- The inclusions of the Hodge filtration steps commute with the maps induced by a morphism. -/
@[reassoc (attr := simp)]
theorem Hom.hodgeFiltrationMap_comp_hodgeFiltrationToTotal (f : Hom X Y) (p : ℤ) :
    f.hodgeFiltrationMap p ≫ Y.hodgeFiltrationToTotal p =
      X.hodgeFiltrationToTotal p ≫ f.totalMap := by
  ext n x
  exact Subtype.ext (by simp)

end Hom

end DolbeaultComplex

end TauCeti.Hodge
