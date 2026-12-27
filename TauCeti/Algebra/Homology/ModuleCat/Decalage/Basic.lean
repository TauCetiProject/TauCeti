/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Regular.NatCast

/-!
# The principal décalage of a cochain complex of modules

Let `R` be a commutative ring, `f ∈ R`, and `C` a `ℤ`-graded cochain complex of `R`-modules. The
*divisibility submodule* `E_f(C)ⁿ ⊆ Cⁿ` consists of the `x` whose differential is divisible by `f`,
that is `f • y = d x` for some `y`. When multiplication by `f` is injective on every term of `C`,
the element `y` is unique, it is again in `E_f(C)ⁿ⁺¹`, and `x ↦ y` is an `R`-linear map `δ`,
the *divided differential*, with `δ ∘ δ = 0`. The resulting complex `E_f(C)` is the *principal
décalage* of `C`. Multiplication by `fⁿ` in degree `n` identifies it with the subcomplex
`η_f C ⊆ C[1/f]`, `(η_f C)ⁿ = {x ∈ fⁿ Cⁿ | d x ∈ fⁿ⁺¹ Cⁿ⁺¹}`; the comparison in all integer
degrees is constructed in `TauCeti.Algebra.Homology.ModuleCat.Decalage.Localization`.

A cocycle of `E_f(C)` is the same as a cocycle of `C`, and a cocycle `z` is a coboundary of
`E_f(C)` exactly when `f • z` is a coboundary of `C`. So sending the class of a cocycle of `C` to
its class in `E_f(C)` is a surjection `Hⁿ(C) ⟶ Hⁿ(E_f(C))` with kernel the `f`-torsion
`Hⁿ(C)[f]`, natural in `C`: décalage removes exactly the `f`-torsion of the cohomology, and it
preserves quasi-isomorphisms between complexes with `f`-torsion-free terms. This is the input
for deriving `E_f` and for the décalage functors `Lη_f` of integral `p`-adic Hodge theory, such as
`Lη_μ` over `A_inf`. When the differential of `C` is `f` times that of a complex `D` with the
same terms, décalage divides the differential by `f`: `E_f(C) ≅ D`. For `f = p` a natural number,
the underlying complex of abelian groups of `E_p(C)` is the normalized décalage
`CochainComplex.normalizedDecalage` of the underlying complex of abelian groups of `C`
(`CochainComplex.forget₂PrincipalDecalageIso`).

## Main definitions

* `CochainComplex.decalageSubmodule C f n`: the elements of `Cⁿ` whose differential is divisible
  by `f`.
* `CochainComplex.principalDecalageD`: the divided differential `δ`, with `f • δ x = d x`.
* `CochainComplex.principalDecalage C f hC`: the complex `E_f(C)`.
* `CochainComplex.principalDecalageι`: the inclusion `E_f(C)ⁿ ⟶ Cⁿ` in one degree.
* `CochainComplex.principalDecalageLift`: the cochain map `K ⟶ E_f(C)` given by maps
  `φⁿ : Kⁿ ⟶ Cⁿ` with `f • φ (d x) = d (φ x)`.
* `CochainComplex.principalDecalageMap`: the cochain map `E_f(C) ⟶ E_f(D)` restricting a cochain
  map `C ⟶ D`.
* `CochainComplex.principalDecalageCyclesIso`: the cocycles of `E_f(C)` are those of `C`.
* `CochainComplex.homologyToPrincipalDecalage`: the map `Hⁿ(C) ⟶ Hⁿ(E_f(C))`.
* `CochainComplex.homologyPrincipalDecalageEquiv`: `Hⁿ(C) ⧸ Hⁿ(C)[f] ≃ₗ[R] Hⁿ(E_f(C))`.
* `CochainComplex.principalDecalageIsoOfCompEqSMul`: if, under termwise isomorphisms, the
  differential of `C` is `f` times that of `D`, then `E_f(C) ≅ D`.
* `CochainComplex.forget₂PrincipalDecalageIso`: for `f = p` a natural number, `E_p(C)` and the
  normalized décalage have the same underlying complex of abelian groups.

## Main results

* `CochainComplex.isPullback_decalageSubmodule`: `E_f(C)ⁿ` is the pullback of the differential and
  multiplication by `f`.
* `CochainComplex.smul_principalDecalageD`, `CochainComplex.principalDecalageD_eq_iff`: `δ x` is
  the unique `y` with `f • y = d x`.
* `CochainComplex.coe_principalDecalageD_mk_smul`: `δ (f • w) = d w`.
* `CochainComplex.principalDecalageD_eq_zero_iff`: the cocycles of `E_f(C)` are those of `C`.
* `CochainComplex.exists_principalDecalage_d_eq_iff`: an element `z` is a coboundary of `E_f(C)`
  exactly when `f • z` is a coboundary of `C`.
* `CochainComplex.homologyToPrincipalDecalage_surjective`,
  `CochainComplex.ker_homologyToPrincipalDecalage`: `Hⁿ(C) ⟶ Hⁿ(E_f(C))` is surjective with
  kernel `Hⁿ(C)[f]`.
* `CochainComplex.exactAt_principalDecalage_iff`: `E_f(C)` is exact in degree `n` exactly when
  `f` annihilates `Hⁿ(C)`.
* `CochainComplex.homologyMap_comp_homologyToPrincipalDecalage`,
  `CochainComplex.homologyPrincipalDecalageEquiv_naturality`: naturality of these maps.
* `CochainComplex.quasiIso_principalDecalageMap`: `E_f` preserves quasi-isomorphisms.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  arXiv:1602.03148, Definition 6.2, Remark 6.3 and Lemma 6.4.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R]

section Submodule

variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

/-- The elements of `C.X n` whose differential is divisible by `f`: the degree-`n` term of the
principal décalage `E_f(C)`. -/
def decalageSubmodule (n : ℤ) : Submodule R (C.X n) :=
  (LinearMap.range (LinearMap.lsmul R (C.X (n + 1)) f)).comap (C.d n (n + 1)).hom

@[simp]
lemma mem_decalageSubmodule_iff {n : ℤ} {x : C.X n} :
    x ∈ C.decalageSubmodule f n ↔ ∃ y, f • y = C.d n (n + 1) x := by
  simp [decalageSubmodule]

variable {C f} in
/-- An element whose differential is `f • y` lies in `E_f(C)`. -/
lemma mem_decalageSubmodule_of_smul_eq {n : ℤ} {x : C.X n} {y : C.X (n + 1)}
    (h : f • y = C.d n (n + 1) x) : x ∈ C.decalageSubmodule f n :=
  (C.mem_decalageSubmodule_iff f).2 ⟨y, h⟩

variable {C} in
/-- Every cocycle lies in `E_f(C)`. -/
lemma mem_decalageSubmodule_of_d_eq_zero {n : ℤ} {x : C.X n} (hx : C.d n (n + 1) x = 0) :
    x ∈ C.decalageSubmodule f n :=
  mem_decalageSubmodule_of_smul_eq (y := 0) (by rw [smul_zero, hx])

variable {C} in
/-- Every multiple of `f` lies in `E_f(C)`, since `d (f • x) = f • d x`. -/
lemma smul_mem_decalageSubmodule {n : ℤ} (x : C.X n) : f • x ∈ C.decalageSubmodule f n :=
  mem_decalageSubmodule_of_smul_eq (y := C.d n (n + 1) x) (map_smul _ f x).symm

/-- For `f = 0`, `E_f(C)ⁿ` consists of the cocycles. -/
@[simp]
lemma decalageSubmodule_zero (n : ℤ) :
    C.decalageSubmodule 0 n = LinearMap.ker (C.d n (n + 1)).hom := by
  ext x
  simp [eq_comm]

variable {C f} in
/-- If the differential out of degree `n` is `f` times a map `g`, every element of `Cⁿ` lies in
`E_f(C)ⁿ`. -/
lemma decalageSubmodule_eq_top_of_d_eq_smul {n : ℤ} (g : C.X n ⟶ C.X (n + 1))
    (h : C.d n (n + 1) = f • g) : C.decalageSubmodule f n = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_decalageSubmodule_of_smul_eq (y := g x) (by simp [h])

/-- For a unit `f`, every element lies in `E_f(C)`. -/
lemma decalageSubmodule_eq_top_of_isUnit {f : R} (hf : IsUnit f) (n : ℤ) :
    C.decalageSubmodule f n = ⊤ :=
  decalageSubmodule_eq_top_of_d_eq_smul ((↑hf.unit⁻¹ : R) • C.d n (n + 1))
    (by rw [smul_smul, hf.mul_val_inv, one_smul])

@[simp]
lemma decalageSubmodule_one (n : ℤ) : C.decalageSubmodule 1 n = ⊤ :=
  C.decalageSubmodule_eq_top_of_isUnit isUnit_one n

end Submodule

variable {C : CochainComplex (ModuleCat.{v} R) ℤ} {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f)

section DividedDifferential

/-- The map `x ↦ d x / f` on `E_f(C)ⁿ`, with values in `Cⁿ⁺¹`. -/
private noncomputable def divD (n : ℤ) : C.decalageSubmodule f n →ₗ[R] C.X (n + 1) :=
  (LinearEquiv.ofInjective (LinearMap.lsmul R (C.X (n + 1)) f) (hC (n + 1))).symm.toLinearMap ∘ₗ
    ((C.d n (n + 1)).hom ∘ₗ (C.decalageSubmodule f n).subtype).codRestrict _ fun x ↦ x.property

private lemma smul_divD (n : ℤ) (x : C.decalageSubmodule f n) :
    f • divD hC n x = C.d n (n + 1) x :=
  LinearEquiv.ofInjective_symm_apply (f := LinearMap.lsmul R (C.X (n + 1)) f)
    (h := hC (n + 1)) _

private lemma d_divD (n : ℤ) (x : C.decalageSubmodule f n) :
    C.d (n + 1) (n + 1 + 1) (divD hC n x) = 0 := by
  refine hC (n + 1 + 1) ?_
  beta_reduce
  rw [smul_zero, ← map_smul, smul_divD, HomologicalComplex.d_comp_d_apply]

/-- The divided differential `δ : E_f(C)ⁿ → E_f(C)ⁿ⁺¹`, `x ↦ d x / f`. -/
noncomputable def principalDecalageD (n : ℤ) :
    C.decalageSubmodule f n →ₗ[R] C.decalageSubmodule f (n + 1) :=
  (divD hC n).codRestrict _ fun x ↦ C.mem_decalageSubmodule_of_d_eq_zero f (d_divD hC n x)

/-- The divisibility equation `f • δ x = d x`. -/
lemma smul_principalDecalageD (n : ℤ) (x : C.decalageSubmodule f n) :
    f • (principalDecalageD hC n x : C.X (n + 1)) = C.d n (n + 1) x :=
  smul_divD hC n x

/-- `δ x` is the unique `y` with `f • y = d x`. -/
lemma principalDecalageD_eq_iff {n : ℤ} {x : C.decalageSubmodule f n} {y : C.X (n + 1)} :
    (principalDecalageD hC n x : C.X (n + 1)) = y ↔ f • y = C.d n (n + 1) x :=
  ⟨fun h ↦ h ▸ smul_principalDecalageD hC n x,
    fun h ↦ hC (n + 1) ((smul_principalDecalageD hC n x).trans h.symm)⟩

/-- The degree-`n` term of `E_f(C)` is the pullback of the differential of `C` and multiplication
by `f`. The projections are the inclusion into `Cⁿ` and the divided differential. -/
lemma isPullback_decalageSubmodule (n : ℤ) :
    IsPullback (ModuleCat.ofHom (C.decalageSubmodule f n).subtype)
      (ModuleCat.ofHom ((C.decalageSubmodule f (n + 1)).subtype ∘ₗ principalDecalageD hC n))
      (C.d n (n + 1)) (f • 𝟙 (C.X (n + 1))) where
  w := by
    ext x
    exact (smul_principalDecalageD hC n x).symm
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ ModuleCat.ofHom (s.fst.hom.codRestrict _ fun x ↦
      mem_decalageSubmodule_of_smul_eq (ConcreteCategory.congr_hom s.condition x).symm))
    (fun s ↦ rfl)
    (fun s ↦ by
      ext x
      exact (principalDecalageD_eq_iff hC).2 (ConcreteCategory.congr_hom s.condition x).symm)
    (fun s m hm _ ↦ by
      ext x : 2
      exact Subtype.ext (ConcreteCategory.congr_hom hm x))⟩

/-- The divided differential takes values in the cocycles of `C`. -/
@[simp]
lemma d_principalDecalageD (n : ℤ) (x : C.decalageSubmodule f n) :
    C.d (n + 1) (n + 1 + 1) (principalDecalageD hC n x) = 0 :=
  d_divD hC n x

/-- The divided differential squares to zero. -/
@[simp]
lemma principalDecalageD_comp_principalDecalageD (n : ℤ) :
    principalDecalageD hC (n + 1) ∘ₗ principalDecalageD hC n = 0 := by
  ext x
  exact (principalDecalageD_eq_iff hC).2 (by simp)

/-- An element of `E_f(C)` is killed by `δ` exactly when it is a cocycle of `C`. -/
@[simp]
lemma principalDecalageD_eq_zero_iff {n : ℤ} {x : C.decalageSubmodule f n} :
    principalDecalageD hC n x = 0 ↔ C.d n (n + 1) x = 0 := by
  rw [← Submodule.coe_eq_zero, principalDecalageD_eq_iff, smul_zero, eq_comm]

/-- The kernel of `δ` is the preimage of the cocycles of `C` under the inclusion `E_f(C)ⁿ ⊆ Cⁿ`. -/
lemma ker_principalDecalageD (n : ℤ) :
    LinearMap.ker (principalDecalageD hC n) =
      (LinearMap.ker (C.d n (n + 1)).hom).comap (C.decalageSubmodule f n).subtype := by
  ext x
  exact principalDecalageD_eq_zero_iff hC

/-- For `f = 1` the divided differential is the differential of `C`. -/
@[simp]
lemma coe_principalDecalageD_one (hC : ∀ n, IsSMulRegular (C.X n) (1 : R)) (n : ℤ)
    (x : C.decalageSubmodule 1 n) :
    (principalDecalageD hC n x : C.X (n + 1)) = C.d n (n + 1) x :=
  (principalDecalageD_eq_iff hC).2 (one_smul R _)

/-- The divided differential sends the multiple `f • w ∈ E_f(C)ⁿ` of any `w ∈ Cⁿ` to `d w`. -/
@[simp]
lemma coe_principalDecalageD_mk_smul {n : ℤ} (w : C.X n) :
    (principalDecalageD hC n ⟨f • w, smul_mem_decalageSubmodule f w⟩ : C.X (n + 1)) =
      C.d n (n + 1) w :=
  (principalDecalageD_eq_iff hC).2 (map_smul _ f w).symm

end DividedDifferential

section Complex

variable (C f) in
/-- The principal décalage `E_f(C)` of a cochain complex of `R`-modules on whose terms
multiplication by `f` is injective: the elements `x` with `d x` divisible by `f`, with
differential `x ↦ d x / f`. -/
noncomputable abbrev principalDecalage : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (C.decalageSubmodule f n))
    (fun n ↦ ModuleCat.ofHom (principalDecalageD hC n))
    (fun n ↦ by ext1; exact principalDecalageD_comp_principalDecalageD hC n)

lemma principalDecalage_d_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    (C.principalDecalage f hC).d n (n + 1) x = principalDecalageD hC n x := by
  simp only [principalDecalage, CochainComplex.of_d, ModuleCat.hom_ofHom]

/-- The cocycles of `E_f(C)` are the elements of `E_f(C)` that are cocycles of `C`. -/
lemma principalDecalage_d_eq_zero_iff {n : ℤ} {x : C.decalageSubmodule f n} :
    (C.principalDecalage f hC).d n (n + 1) x = 0 ↔ C.d n (n + 1) x = 0 := by
  rw [principalDecalage_d_apply, principalDecalageD_eq_zero_iff]

/-- The differential of `E_f(C)` multiplied by `f` is the differential of `C`. -/
lemma smul_principalDecalage_d (i j : ℤ) (x : C.decalageSubmodule f i) :
    f • Subtype.val ((C.principalDecalage f hC).d i j x) = C.d i j x := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [principalDecalage_d_apply, smul_principalDecalageD]
  · rw [(C.principalDecalage f hC).shape i j hij, C.shape i j hij]
    simp

/-- Multiplication by `f` is injective on every term of `E_f(C)`. -/
lemma isSMulRegular_principalDecalage (n : ℤ) :
    IsSMulRegular ((C.principalDecalage f hC).X n) f :=
  (hC n).of_injective (C.decalageSubmodule f n).subtype Subtype.val_injective

/-- A zero term of `C` gives a zero term of `E_f(C)`. -/
lemma isZero_principalDecalage_X {n : ℤ} (h : Limits.IsZero (C.X n)) :
    Limits.IsZero ((C.principalDecalage f hC).X n) :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  ModuleCat.isZero_of_subsingleton (ModuleCat.of R (C.decalageSubmodule f n))

/-- The principal décalage of a zero complex is zero. -/
lemma isZero_principalDecalage (h : Limits.IsZero C) :
    Limits.IsZero (C.principalDecalage f hC) :=
  (Limits.IsZero.iff_id_eq_zero _).2 <| HomologicalComplex.hom_ext _ _ fun n ↦
    (isZero_principalDecalage_X hC ((HomologicalComplex.eval _ _ n).map_isZero h)).eq_of_src _ _

/-- An element `z` of `Cʲ` is the differential of an element of `E_f(C)ⁱ` exactly when `f • z` is
the differential of an element of `Cⁱ`. -/
lemma exists_principalDecalage_d_eq_iff {i j : ℤ} (hij : i + 1 = j) (z : C.X j) :
    (∃ y : C.decalageSubmodule f i, Subtype.val ((C.principalDecalage f hC).d i j y) = z) ↔
      ∃ y : C.X i, C.d i j y = f • z := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.val, by rw [← smul_principalDecalage_d hC, hy]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  subst hij
  refine ⟨⟨y, mem_decalageSubmodule_of_smul_eq hy.symm⟩, hC (i + 1) ?_⟩
  beta_reduce
  rw [smul_principalDecalage_d hC, hy]

variable (C f) in
/-- The inclusion of the degree-`n` term of `E_f(C)` into `Cⁿ`. -/
noncomputable def principalDecalageι (n : ℤ) : (C.principalDecalage f hC).X n ⟶ C.X n :=
  ModuleCat.ofHom (X := C.decalageSubmodule f n) (C.decalageSubmodule f n).subtype

@[simp]
lemma principalDecalageι_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    C.principalDecalageι f hC n x = x.val :=
  (rfl)

instance (n : ℤ) : Mono (C.principalDecalageι f hC n) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The inclusions `E_f(C)ⁿ ⟶ Cⁿ` commute with the differentials up to the factor `f`. -/
@[reassoc]
lemma smul_principalDecalage_d_comp_principalDecalageι (i j : ℤ) :
    f • ((C.principalDecalage f hC).d i j ≫ C.principalDecalageι f hC j) =
      C.principalDecalageι f hC i ≫ C.d i j := by
  ext x
  exact smul_principalDecalage_d hC i j x

/-- Two cochain maps into `E_f(C)` are equal if they agree after the inclusions
`E_f(C)ⁿ ⟶ Cⁿ`. -/
lemma principalDecalage_hom_ext {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {φ ψ : K ⟶ C.principalDecalage f hC}
    (h : ∀ n, φ.f n ≫ C.principalDecalageι f hC n = ψ.f n ≫ C.principalDecalageι f hC n) :
    φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (cancel_mono _).1 (h n)

section Lift

variable {K : CochainComplex (ModuleCat.{v} R) ℤ} (φ : ∀ n, K.X n ⟶ C.X n)
  (hφ : ∀ n, f • (K.d n (n + 1) ≫ φ (n + 1)) = φ n ≫ C.d n (n + 1))

/-- The degree-`n` component of `principalDecalageLift`. -/
private noncomputable def principalDecalageLiftF (n : ℤ) :
    K.X n ⟶ (C.principalDecalage f hC).X n :=
  ModuleCat.ofHom (Y := C.decalageSubmodule f n) ((φ n).hom.codRestrict _ fun x ↦
    mem_decalageSubmodule_of_smul_eq (y := φ (n + 1) (K.d n (n + 1) x))
      (ConcreteCategory.congr_hom (hφ n) x))

private lemma principalDecalageLiftF_comp_ι (n : ℤ) :
    principalDecalageLiftF hC φ hφ n ≫ C.principalDecalageι f hC n = φ n :=
  rfl

/-- The universal property of `E_f(C)`: maps `φⁿ : Kⁿ ⟶ Cⁿ` with `f • φ (d x) = d (φ x)` are the
components of a cochain map `K ⟶ E_f(C)`. -/
noncomputable def principalDecalageLift : K ⟶ C.principalDecalage f hC :=
  CochainComplex.ofHom (principalDecalageLiftF hC φ hφ) fun n ↦ by
    rw [← cancel_mono (C.principalDecalageι f hC (n + 1))]
    ext x
    refine hC (n + 1) ?_
    have h := ConcreteCategory.congr_hom
      (smul_principalDecalage_d_comp_principalDecalageι hC n (n + 1))
      (principalDecalageLiftF hC φ hφ n x)
    exact (ConcreteCategory.congr_hom (hφ n) x).trans h.symm

@[reassoc (attr := simp)]
lemma principalDecalageLift_f_comp_principalDecalageι (n : ℤ) :
    (principalDecalageLift hC φ hφ).f n ≫ C.principalDecalageι f hC n = φ n :=
  principalDecalageLiftF_comp_ι hC φ hφ n

@[simp]
lemma principalDecalageLift_f_apply (n : ℤ) (x : K.X n) :
    Subtype.val ((principalDecalageLift hC φ hφ).f n x) = φ n x :=
  (rfl)

end Lift

end Complex

section Map

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)

variable (f) in
/-- A cochain map sends `E_f(C)` into `E_f(D)`. -/
lemma map_mem_decalageSubmodule (φ : C ⟶ D) {n : ℤ} {x : C.X n}
    (hx : x ∈ C.decalageSubmodule f n) : φ.f n x ∈ D.decalageSubmodule f n := by
  obtain ⟨y, hy⟩ := (C.mem_decalageSubmodule_iff f).1 hx
  exact mem_decalageSubmodule_of_smul_eq (y := φ.f (n + 1) y) (by
    rw [← map_smul, hy, HomologicalComplex.Hom.comm_apply])

/-- The cochain map `E_f(C) ⟶ E_f(D)` induced by a cochain map `φ : C ⟶ D`: it is `φ` on
elements. -/
noncomputable def principalDecalageMap (φ : C ⟶ D) :
    C.principalDecalage f hC ⟶ D.principalDecalage f hD :=
  principalDecalageLift hD (fun n ↦ C.principalDecalageι f hC n ≫ φ.f n) fun n ↦ by
    rw [Category.assoc, φ.comm, ← smul_principalDecalage_d_comp_principalDecalageι_assoc,
      Linear.smul_comp, Category.assoc]

@[reassoc (attr := simp)]
lemma principalDecalageMap_f_comp_principalDecalageι (φ : C ⟶ D) (n : ℤ) :
    (principalDecalageMap hC hD φ).f n ≫ D.principalDecalageι f hD n =
      C.principalDecalageι f hC n ≫ φ.f n :=
  principalDecalageLift_f_comp_principalDecalageι ..

@[simp]
lemma principalDecalageMap_f_apply (φ : C ⟶ D) (n : ℤ) (x : C.decalageSubmodule f n) :
    Subtype.val ((principalDecalageMap hC hD φ).f n x) = φ.f n x :=
  (rfl)

@[simp]
lemma principalDecalageMap_id : principalDecalageMap hC hC (𝟙 C) = 𝟙 _ := by
  ext n x
  rfl

@[simp]
lemma principalDecalageMap_zero : principalDecalageMap hC hD (0 : C ⟶ D) = 0 := by
  ext n x
  rfl

@[simp]
lemma principalDecalageMap_comp {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (hK : ∀ n, IsSMulRegular (K.X n) f) (φ : C ⟶ D) (ψ : D ⟶ K) :
    principalDecalageMap hC hK (φ ≫ ψ) =
      principalDecalageMap hC hD φ ≫ principalDecalageMap hD hK ψ := by
  ext n x
  rfl

end Map

section SMulDifferential

/-! ### Complexes whose differential is divisible by `f`

If `C` has the terms of a complex `D` and `f` times its differential, then every element of `C`
lies in `E_f(C)`, the divided differential is the differential of `D`, and `E_f(C) ≅ D`. -/

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (e : ∀ n, C.X n ≅ D.X n)
  (he : ∀ i j, C.d i j ≫ (e j).hom = f • ((e i).hom ≫ D.d i j))

include he in
/-- If, under termwise isomorphisms, the differential of `C` is `f` times that of `D`, then every
element of `C` lies in `E_f(C)`. -/
lemma decalageSubmodule_eq_top_of_comp_eq_smul (n : ℤ) : C.decalageSubmodule f n = ⊤ :=
  decalageSubmodule_eq_top_of_d_eq_smul ((e n).hom ≫ D.d n (n + 1) ≫ (e (n + 1)).inv) (by
    rw [← cancel_mono (e (n + 1)).hom, he]
    simp)

include he in
/-- If, under termwise isomorphisms, the differential of `C` is `f` times that of `D`, then the
divided differential of `E_f(C)` is the differential of `D`. -/
lemma hom_principalDecalageD_of_comp_eq_smul (n : ℤ) (x : C.decalageSubmodule f n) :
    (e (n + 1)).hom (principalDecalageD hC n x) = D.d n (n + 1) ((e n).hom x) := by
  refine ((hC (n + 1)).of_injective (e (n + 1)).symm.toLinearEquiv
    (e (n + 1)).symm.toLinearEquiv.injective) ?_
  have h := ConcreteCategory.congr_hom (he n (n + 1)) x.val
  simp only [ModuleCat.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply] at h
  simp [← map_smul, ← h, smul_principalDecalageD]

/-- The principal décalage divides the differential by `f`: if, under termwise isomorphisms
`e n : Cⁿ ≅ Dⁿ`, the differential of `C` is `f` times that of `D`, then `E_f(C) ≅ D`, by `e n` on
underlying elements. -/
noncomputable def principalDecalageIsoOfCompEqSMul : C.principalDecalage f hC ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofTop _ (decalageSubmodule_eq_top_of_comp_eq_smul e he n)).toModuleIso ≪≫
      e n)
    (by
      rintro n _ rfl
      ext x
      simpa [principalDecalage_d_apply] using
        (hom_principalDecalageD_of_comp_eq_smul hC e he n x).symm)

@[simp]
lemma principalDecalageIsoOfCompEqSMul_hom_f_apply (n : ℤ) (x : C.decalageSubmodule f n) :
    (principalDecalageIsoOfCompEqSMul hC e he).hom.f n x = (e n).hom x :=
  (rfl)

@[simp]
lemma principalDecalageIsoOfCompEqSMul_inv_f_apply (n : ℤ) (y : D.X n) :
    Subtype.val ((principalDecalageIsoOfCompEqSMul hC e he).inv.f n y) = (e n).inv y :=
  (rfl)

end SMulDifferential

section Homology

variable (f) in
/-- A cocycle of `C`, as an element of `E_f(C)`. -/
private noncomputable def cyclesToDecalage (n : ℤ) : C.cycles n →ₗ[R] C.decalageSubmodule f n :=
  (C.iCycles n).hom.codRestrict _ fun z ↦
    C.mem_decalageSubmodule_of_d_eq_zero f (C.moduleCat_d_iCycles_apply n (n + 1) z)

private lemma cyclesToDecalage_apply (n : ℤ) (z : C.cycles n) :
    Subtype.val (cyclesToDecalage f n z) = C.iCycles n z :=
  LinearMap.codRestrict_apply _ _ _

private lemma d_cyclesToDecalage (n : ℤ) (z : C.cycles n) :
    (C.principalDecalage f hC).d n (n + 1) (cyclesToDecalage f n z) = 0 := by
  rw [principalDecalage_d_eq_zero_iff]
  exact C.moduleCat_d_iCycles_apply n (n + 1) z

variable (f) in
/-- The cocycles of the principal décalage `E_f(C)` are the cocycles of `C`: an element of
`E_f(C)ⁿ` is killed by `δ` exactly when it is killed by `d`. -/
noncomputable def principalDecalageCyclesIso (n : ℤ) :
    (C.principalDecalage f hC).cycles n ≅ C.cycles n where
  hom := C.liftCycles ((C.principalDecalage f hC).iCycles n ≫
      ModuleCat.ofHom (X := (C.principalDecalage f hC).X n) (Y := C.X n)
        (C.decalageSubmodule f n).subtype) (n + 1) (by simp) (by
    ext z
    exact (principalDecalage_d_eq_zero_iff hC).1
      ((C.principalDecalage f hC).moduleCat_d_iCycles_apply n (n + 1) z))
  inv := (C.principalDecalage f hC).liftCycles
    (ModuleCat.ofHom (X := C.cycles n) (Y := (C.principalDecalage f hC).X n)
      (cyclesToDecalage f n)) (n + 1) (by simp) (by
    ext z : 2
    exact d_cyclesToDecalage hC n z)
  hom_inv_id := by
    ext z : 2
    refine (C.principalDecalage f hC).moduleCat_iCycles_injective n (Subtype.ext ?_)
    exact ((congrArg Subtype.val (ConcreteCategory.congr_hom
      ((C.principalDecalage f hC).liftCycles_i _ _ _ _) _)).trans
        (cyclesToDecalage_apply _ _)).trans
          (ConcreteCategory.congr_hom (C.liftCycles_i _ _ _ _) z)
  inv_hom_id := by
    ext z : 2
    refine C.moduleCat_iCycles_injective n ?_
    exact (ConcreteCategory.congr_hom (C.liftCycles_i _ _ _ _) _).trans
      ((congrArg Subtype.val (ConcreteCategory.congr_hom
        ((C.principalDecalage f hC).liftCycles_i _ _ _ _) z)).trans (cyclesToDecalage_apply _ z))

/-- `principalDecalageCyclesIso` does not change the underlying element of a cocycle. -/
@[simp]
lemma iCycles_principalDecalageCyclesIso_hom_apply (n : ℤ)
    (z : (C.principalDecalage f hC).cycles n) :
    C.iCycles n ((C.principalDecalageCyclesIso f hC n).hom z) =
      Subtype.val ((C.principalDecalage f hC).iCycles n z) := by
  dsimp only [principalDecalageCyclesIso]
  exact ConcreteCategory.congr_hom (C.liftCycles_i _ _ _ _) z

/-- The inverse of `principalDecalageCyclesIso` does not change the underlying element of a
cocycle. -/
@[simp]
lemma iCycles_principalDecalageCyclesIso_inv_apply (n : ℤ) (z : C.cycles n) :
    Subtype.val ((C.principalDecalage f hC).iCycles n
      ((C.principalDecalageCyclesIso f hC n).inv z)) = C.iCycles n z := by
  dsimp only [principalDecalageCyclesIso]
  exact congrArg Subtype.val
    (ConcreteCategory.congr_hom ((C.principalDecalage f hC).liftCycles_i _ _ _ _) z)

/-- The class in `Hⁿ(E_f(C))` of a cocycle of `C`. -/
private noncomputable def cyclesToHomologyPrincipalDecalage (n : ℤ) :
    C.cycles n →ₗ[R] (C.principalDecalage f hC).homology n :=
  (C.principalDecalage f hC).moduleCatHomologyClass (CochainComplex.next ℤ n)
    (cyclesToDecalage f n) (d_cyclesToDecalage hC n)

/-- A cocycle `z` of `C` has zero class in `Hⁿ(E_f(C))` exactly when `f • z` is a coboundary
of `C`. -/
private lemma cyclesToHomologyPrincipalDecalage_eq_zero_iff {n : ℤ} (z : C.cycles n) :
    cyclesToHomologyPrincipalDecalage hC n z = 0 ↔
      ∃ y : C.X (n - 1), C.d (n - 1) n y = f • C.iCycles n z := by
  rw [cyclesToHomologyPrincipalDecalage, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _
    _ (CochainComplex.prev ℤ n), ← exists_principalDecalage_d_eq_iff hC (sub_add_cancel n 1)]
  exact exists_congr fun y ↦ Subtype.ext_iff

private lemma cyclesToHomologyPrincipalDecalage_surjective (n : ℤ) :
    Function.Surjective (cyclesToHomologyPrincipalDecalage hC n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx ↦
    ⟨C.moduleCatCyclesMk x.val (n + 1) (CochainComplex.next ℤ n)
      ((principalDecalage_d_eq_zero_iff hC).1 hx),
      Subtype.ext (C.iCycles_moduleCatCyclesMk _ _ _ _ _)⟩

variable (f) in
/-- The map `Hⁿ(C) ⟶ Hⁿ(E_f(C))` sending the class of a cocycle of `C` to its class as a cocycle
of the principal décalage `E_f(C)`. It is surjective, with kernel the `f`-torsion of `Hⁿ(C)`. -/
noncomputable def homologyToPrincipalDecalage (n : ℤ) :
    C.homology n ⟶ (C.principalDecalage f hC).homology n :=
  (C.homologyIsCokernel (n - 1) n (CochainComplex.prev ℤ n)).desc (Limits.CokernelCofork.ofπ
    (ModuleCat.ofHom (cyclesToHomologyPrincipalDecalage hC n)) (by
      ext y
      refine (cyclesToHomologyPrincipalDecalage_eq_zero_iff hC _).2 ⟨f • y, ?_⟩
      rw [map_smul]
      exact congrArg (f • ·) (C.moduleCat_iCycles_toCycles_apply n (n - 1) y).symm))

private lemma homologyToPrincipalDecalage_homologyπ (n : ℤ) (z : C.cycles n) :
    C.homologyToPrincipalDecalage f hC n (C.homologyπ n z) =
      cyclesToHomologyPrincipalDecalage hC n z := by
  rw [← ModuleCat.comp_apply]
  exact ConcreteCategory.congr_hom
    (Limits.Cofork.IsColimit.π_desc (C.homologyIsCokernel (n - 1) n (CochainComplex.prev ℤ n))) z

/-- `homologyToPrincipalDecalage` sends the class of a cocycle of `C` to the class of the same
cocycle of `E_f(C)`. -/
@[simp]
lemma homologyToPrincipalDecalage_homologyπ_apply (n : ℤ) (z : C.cycles n) :
    C.homologyToPrincipalDecalage f hC n (C.homologyπ n z) =
      (C.principalDecalage f hC).homologyπ n ((C.principalDecalageCyclesIso f hC n).inv z) := by
  rw [homologyToPrincipalDecalage_homologyπ, cyclesToHomologyPrincipalDecalage,
    HomologicalComplex.moduleCatHomologyClass_apply]
  congr 1
  refine (C.principalDecalage f hC).moduleCat_iCycles_injective n (Subtype.ext ?_)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, iCycles_principalDecalageCyclesIso_inv_apply,
    cyclesToDecalage_apply]

/-- `homologyToPrincipalDecalage` sends the class of a cocycle of `C` to the class of the same
cocycle of `E_f(C)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyToPrincipalDecalage (n : ℤ) :
    C.homologyπ n ≫ C.homologyToPrincipalDecalage f hC n =
      (C.principalDecalageCyclesIso f hC n).inv ≫ (C.principalDecalage f hC).homologyπ n := by
  ext z : 2
  exact homologyToPrincipalDecalage_homologyπ_apply hC n z

/-- `homologyToPrincipalDecalage` sends the class of a cocycle of `C` lying in `E_f(C)` to its
class as a cocycle of `E_f(C)`. -/
lemma homologyToPrincipalDecalage_homologyπ_moduleCatCyclesMk {n : ℤ}
    (x : C.decalageSubmodule f n) (hx : (C.principalDecalage f hC).d n (n + 1) x = 0) :
    C.homologyToPrincipalDecalage f hC n (C.homologyπ n (C.moduleCatCyclesMk x.val (n + 1)
      (CochainComplex.next ℤ n)
        ((principalDecalage_d_eq_zero_iff hC).1 hx))) =
      (C.principalDecalage f hC).homologyπ n
        ((C.principalDecalage f hC).moduleCatCyclesMk x (n + 1) (CochainComplex.next ℤ n) hx) := by
  rw [homologyToPrincipalDecalage_homologyπ, cyclesToHomologyPrincipalDecalage,
    HomologicalComplex.moduleCatHomologyClass_apply]
  congr
  exact Subtype.ext (C.iCycles_moduleCatCyclesMk _ _ _ _ _)

/-- Every cohomology class of `E_f(C)` is the class of a cocycle of `C`. -/
lemma homologyToPrincipalDecalage_surjective (n : ℤ) :
    Function.Surjective (C.homologyToPrincipalDecalage f hC n) := by
  intro x
  obtain ⟨z, rfl⟩ := cyclesToHomologyPrincipalDecalage_surjective hC n x
  exact ⟨C.homologyπ n z, homologyToPrincipalDecalage_homologyπ hC n z⟩

/-- A class of `Hⁿ(C)` vanishes in `Hⁿ(E_f(C))` exactly when it is killed by `f`. -/
lemma homologyToPrincipalDecalage_apply_eq_zero_iff {n : ℤ} (x : C.homology n) :
    C.homologyToPrincipalDecalage f hC n x = 0 ↔ f • x = 0 := by
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective n x
  rw [homologyToPrincipalDecalage_homologyπ, cyclesToHomologyPrincipalDecalage_eq_zero_iff]
  conv_rhs => rw [← map_smul, C.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev ℤ n)]
  refine exists_congr fun y ↦ ?_
  rw [← (C.moduleCat_iCycles_injective n).eq_iff, C.moduleCat_iCycles_toCycles_apply, map_smul]

/-- The kernel of `Hⁿ(C) ⟶ Hⁿ(E_f(C))` is the `f`-torsion submodule `Hⁿ(C)[f]`. -/
lemma ker_homologyToPrincipalDecalage (n : ℤ) :
    LinearMap.ker (C.homologyToPrincipalDecalage f hC n).hom =
      Submodule.torsionBy R (C.homology n) f := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_torsionBy_iff]
  exact homologyToPrincipalDecalage_apply_eq_zero_iff hC x

variable (f) in
/-- The cohomology of the principal décalage: `Hⁿ(C) ⧸ Hⁿ(C)[f] ≃ₗ[R] Hⁿ(E_f(C))`, induced by
sending a cocycle of `C` to its class as a cocycle of `E_f(C)`. -/
noncomputable def homologyPrincipalDecalageEquiv (n : ℤ) :
    (C.homology n ⧸ Submodule.torsionBy R (C.homology n) f) ≃ₗ[R]
      (C.principalDecalage f hC).homology n :=
  (Submodule.quotEquivOfEq _ _ (C.ker_homologyToPrincipalDecalage hC n).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (C.homologyToPrincipalDecalage_surjective hC n))

/-- `homologyPrincipalDecalageEquiv` sends the class of `x` modulo `f`-torsion to the image of `x`
under `homologyToPrincipalDecalage`. -/
@[simp]
lemma homologyPrincipalDecalageEquiv_mk {n : ℤ} (x : C.homology n) :
    C.homologyPrincipalDecalageEquiv f hC n (Submodule.Quotient.mk x) =
      C.homologyToPrincipalDecalage f hC n x := by
  simp [homologyPrincipalDecalageEquiv, LinearMap.quotKerEquivOfSurjective]

/-- The principal décalage `E_f(C)` is exact in degree `n` exactly when `f` annihilates `Hⁿ(C)`. -/
lemma exactAt_principalDecalage_iff {n : ℤ} :
    (C.principalDecalage f hC).ExactAt n ↔ ∀ x : C.homology n, f • x = 0 := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun _ x ↦ (homologyToPrincipalDecalage_apply_eq_zero_iff hC x).1
    (Subsingleton.elim _ _), fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := C.homologyToPrincipalDecalage_surjective hC n a
  obtain ⟨b, rfl⟩ := C.homologyToPrincipalDecalage_surjective hC n b
  rw [(homologyToPrincipalDecalage_apply_eq_zero_iff hC a).2 (h a),
    (homologyToPrincipalDecalage_apply_eq_zero_iff hC b).2 (h b)]

section Naturality

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- The identification of the cocycles of `E_f(C)` with those of `C` is natural in `C`. -/
@[reassoc]
lemma cyclesMap_comp_principalDecalageCyclesIso_inv (φ : C ⟶ D) (n : ℤ) :
    HomologicalComplex.cyclesMap φ n ≫ (D.principalDecalageCyclesIso f hD n).inv =
      (C.principalDecalageCyclesIso f hC n).inv ≫
        HomologicalComplex.cyclesMap (principalDecalageMap hC hD φ) n := by
  ext z
  refine (D.principalDecalage f hD).moduleCat_iCycles_injective n (Subtype.ext ?_)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, iCycles_principalDecalageCyclesIso_inv_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, principalDecalageMap_f_apply,
    iCycles_principalDecalageCyclesIso_inv_apply]

/-- The map `Hⁿ(C) ⟶ Hⁿ(E_f(C))` is natural in `C`. -/
@[reassoc, elementwise]
lemma homologyMap_comp_homologyToPrincipalDecalage (φ : C ⟶ D) (n : ℤ) :
    HomologicalComplex.homologyMap φ n ≫ D.homologyToPrincipalDecalage f hD n =
      C.homologyToPrincipalDecalage f hC n ≫
        HomologicalComplex.homologyMap (principalDecalageMap hC hD φ) n := by
  rw [← cancel_epi (C.homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_homologyToPrincipalDecalage, homologyπ_homologyToPrincipalDecalage_assoc,
    cyclesMap_comp_principalDecalageCyclesIso_inv_assoc hC hD,
    HomologicalComplex.homologyπ_naturality]

/-- The identification `Hⁿ(C) ⧸ Hⁿ(C)[f] ≃ₗ[R] Hⁿ(E_f(C))` is natural in `C`. -/
lemma homologyPrincipalDecalageEquiv_naturality (φ : C ⟶ D) (n : ℤ) :
    (HomologicalComplex.homologyMap (principalDecalageMap hC hD φ) n).hom ∘ₗ
        (C.homologyPrincipalDecalageEquiv f hC n).toLinearMap =
      (D.homologyPrincipalDecalageEquiv f hD n).toLinearMap ∘ₗ
        (Submodule.torsionBy R (C.homology n) f).mapQ (Submodule.torsionBy R (D.homology n) f)
          (HomologicalComplex.homologyMap φ n).hom (fun x hx ↦ by
            rw [Submodule.mem_comap, Submodule.mem_torsionBy_iff, ← map_smul,
              (Submodule.mem_torsionBy_iff _ _).1 hx, map_zero]) := by
  ext x
  simpa using (homologyMap_comp_homologyToPrincipalDecalage_apply hC hD φ n x).symm

/-- The principal décalage preserves quasi-isomorphisms in each degree. -/
instance quasiIsoAt_principalDecalageMap (φ : C ⟶ D) (n : ℤ) [QuasiIsoAt φ n] :
    QuasiIsoAt (principalDecalageMap hC hD φ) n := by
  have hφ := (ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap φ n)).1
    ((quasiIsoAt_iff_isIso_homologyMap φ n).1 inferInstance)
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := C.homologyToPrincipalDecalage_surjective hC n x
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
      homologyToPrincipalDecalage_apply_eq_zero_iff, ← map_smul] at hx
    rw [homologyToPrincipalDecalage_apply_eq_zero_iff]
    exact hφ.1 (hx.trans (map_zero _).symm)
  · obtain ⟨y, rfl⟩ := D.homologyToPrincipalDecalage_surjective hD n y
    obtain ⟨x, rfl⟩ := hφ.2 y
    exact ⟨_, (homologyMap_comp_homologyToPrincipalDecalage_apply hC hD φ n x).symm⟩

/-- The principal décalage preserves quasi-isomorphisms. -/
instance quasiIso_principalDecalageMap (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso (principalDecalageMap hC hD φ) where
  quasiIsoAt _ := inferInstance

end Naturality

end Homology

section NatCast

variable {p : ℕ} (hC : ∀ n, IsSMulRegular (C.X n) (p : R))

variable (C p) in
/-- For a natural number `p`, the divisibility submodule `E_p(C)ⁿ` of `C` is the divisibility
subgroup of the underlying complex of abelian groups. -/
lemma toAddSubgroup_decalageSubmodule_natCast (n : ℤ) :
    (C.decalageSubmodule (p : R) n).toAddSubgroup =
      decalageAddSubgroup
        (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj C) p n := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, mem_decalageSubmodule_iff, Nat.cast_smul_eq_nsmul]
  exact (mem_decalageAddSubgroup_iff
    (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj C) p
    (x := x)).symm

/-- For a natural number `p`, the underlying complex of abelian groups of the principal décalage
`E_p(C)` is the normalized décalage of the underlying complex of abelian groups of `C`. Both are
`x ↦ d x / p` on the same elements. -/
noncomputable def forget₂PrincipalDecalageIso :
    ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj
        (C.principalDecalage (p : R) hC) ≅
      normalizedDecalage
        (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj C) p
        fun n ↦ (TauCeti.isSMulRegular_natCast_iff (M := C.X n)).1 (hC n) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (AddEquiv.addSubgroupCongr (C.toAddSubgroup_decalageSubmodule_natCast p n)).toAddCommGrpIso)
    (by
      rintro n _ rfl
      ext x
      refine (TauCeti.isSMulRegular_natCast_iff (M := C.X (n + 1))).1 (hC (n + 1)) ?_
      beta_reduce
      rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, smul_normalizedDecalage_d]
      exact ((Nat.cast_smul_eq_nsmul R p _).symm.trans
        (smul_principalDecalage_d hC n (n + 1) x)).symm)

/-- `forget₂PrincipalDecalageIso` does not change the underlying elements. -/
lemma forget₂PrincipalDecalageIso_hom_f_apply (n : ℤ) (x : C.decalageSubmodule (p : R) n) :
    Subtype.val (((forget₂PrincipalDecalageIso hC).hom.f n).hom x) = x.val :=
  (rfl)

/-- The inverse of `forget₂PrincipalDecalageIso` does not change the underlying elements. -/
lemma forget₂PrincipalDecalageIso_inv_f_apply (n : ℤ)
    (x : decalageAddSubgroup
      (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex _).obj C) p n) :
    Subtype.val (((forget₂PrincipalDecalageIso hC).inv.f n).hom x) = x.val :=
  (rfl)

end NatCast

end CochainComplex
