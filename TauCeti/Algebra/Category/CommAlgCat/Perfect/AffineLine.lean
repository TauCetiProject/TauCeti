/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.Colimits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSpace
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.MvPolynomial.Lift
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Perfect.ValuationRing
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The perfect affine line and its point at infinity

The affine line, as a functor on perfect algebras of characteristic `p` over a commutative ring `R`,
sends `S` to its underlying set (`TauCeti.CommAlgCat.PerfectFpAlgCat.affineLine`). Natural maps from
a functor `X` to the affine line are the regular functions on `X`. The affine space with coordinates
indexed by `ι` sends `S` to `ι → S` (`TauCeti.CommAlgCat.PerfectFpAlgCat.affineSpace`).

Over a perfect field `k` of characteristic `p`, the perfect affine line is the spectrum of the
perfection `A` of `k[t]`, and the germ of the perfect projective line at infinity is the spectrum of
the perfection `V` of `k⟦s⟧`, with `s = t⁻¹`. The ring `V` is a valuation ring, and `t ↦ s⁻¹` maps
`A` to its field of fractions `E`. A regular function on the projective line takes the same value at
`t = 0` and at `t = ∞`: if `x ∈ A` and `y ∈ V` agree in `E`, then the value of `x` at `t = 0` is the
value of `y` at `s = 0` (`TauCeti.CommAlgCat.PerfectFpAlgCat.exists_affineLine_germ_infinity`). So
a regular function on a functor `X` takes the same value at the two ends of a map from the
projective line to `X`, given by a family over `A` and an extension of its generic fibre to `V`.

## Main definitions

* `TauCeti.CommAlgCat.PerfectFpAlgCat.affineLine`: the affine line on perfect algebras.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.affineSpace`: the affine space on perfect algebras with a
  given set of coordinates.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.affineSpaceCorepresentableBy`: affine space is corepresented
  by the perfection of the polynomial ring.

## Main results

* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_affineLine_germ_infinity`: a function on the perfect
  affine line and a function on the germ of the perfect projective line at infinity which agree on
  their overlap have the same value at `t = 0` and at `t = ∞`. This is
  `Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq` for perfections.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.exists_isDomain_hom_apply_eq`: two points of a principal open
  subset of the affine line over a perfect domain are joined by a family over a perfect domain.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §3, for perfect schemes.
-/

public section

open CategoryTheory CommAlgCat
open scoped Polynomial PowerSeries

universe w v u

/-- The version of `Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq` for the perfections `A` of
`k[X]` and `V` of `k⟦X⟧`: if `x : A`, evaluated at `t`, and `y : V` have the same image in `E`, then
`x` and `y` have the same value at `X = 0`. -/
private theorem lift_evalRingHom_eq_lift_constantCoeff {p : ℕ} [Fact p.Prime] {k E A V : Type*}
    [CommRing k] [CharP k p] [PerfectRing k p] [CommRing E] [CommRing A] [CharP A p]
    [CommRing V] [CharP V p] (iA : k[X] →+* A) (iV : k⟦X⟧ →+* V) [CharP k⟦X⟧ p]
    [IsPRadical iA p] [IsPRadical iV p] {α : A →+* E} {β : V →+* E}
    (hβ : Function.Injective (β.comp iV)) (hα : α (iA Polynomial.X) * β (iV PowerSeries.X) = 1)
    (hαβ : ∀ c, α (iA (Polynomial.C c)) = β (iV (PowerSeries.C c))) {x : A} {y : V}
    (h : α x = β y) :
    PerfectRing.lift iA (Polynomial.evalRingHom 0) p x =
      PerfectRing.lift iV PowerSeries.constantCoeff p y := by
  -- A common `p`-power of `x` and `y` comes from a polynomial `P` and a power series `B`.
  obtain ⟨n, P, hP⟩ := IsPRadical.pow_mem iA p x
  obtain ⟨m, B, hB⟩ := IsPRadical.pow_mem iV p y
  have hx : x ^ p ^ (n + m) = iA (P ^ p ^ m) := by rw [map_pow, hP, pow_add, pow_mul]
  have hy : y ^ p ^ (n + m) = iV (B ^ p ^ n) := by
    rw [map_pow, hB, pow_add, mul_comm, pow_mul]
  have hPB : (P ^ p ^ m).eval₂ ((β.comp iV).comp PowerSeries.C) (α (iA Polynomial.X)) =
      β.comp iV (B ^ p ^ n) := calc
    _ = α.comp iA (P ^ p ^ m) := by
      rw [← Polynomial.coe_eval₂RingHom]
      exact RingHom.congr_fun (Polynomial.ringHom_ext (by simp [hαβ]) (by simp)) _
    _ = _ := by rw [RingHom.comp_apply, RingHom.comp_apply, ← hx, ← hy, map_pow, map_pow, h]
  refine (PerfectRing.bijective_frobenius (R := k) (p := p ^ (n + m))).1 ?_
  dsimp only
  rw [← map_pow, ← map_pow, hx, hy,
    PerfectRing.lift_comp_apply, PerfectRing.lift_comp_apply]
  exact Polynomial.eval_zero_eq_constantCoeff_of_eval₂_eq hβ hα hPB

/-- The map `t ↦ s⁻¹` from the perfection `A` of `k[t]` to a perfect field `E` over `k⟦s⟧` in which
`s` is not zero. -/
private theorem exists_ringHom_mul_eq_one {p : ℕ} [Fact p.Prime] {k E A : Type*} [CommRing k]
    [CharP k p] [Field E] [CharP E p] [PerfectRing E p] [CommRing A] [CharP A p] (iA : k[X] →+* A)
    [IsPRadical iA p] {γ : k⟦X⟧ →+* E} (hγ : γ PowerSeries.X ≠ 0) :
    ∃ α : A →+* E, α (iA Polynomial.X) * γ PowerSeries.X = 1 ∧
      ∀ c, α (iA (Polynomial.C c)) = γ (PowerSeries.C c) := by
  let e := Polynomial.eval₂RingHom (γ.comp PowerSeries.C) (γ PowerSeries.X)⁻¹
  refine ⟨PerfectRing.lift iA e p, ?_, fun c ↦ ?_⟩
  · rw [PerfectRing.lift_comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      inv_mul_cancel₀ hγ]
  · rw [PerfectRing.lift_comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.comp_apply]

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable (p : ℕ)

/-- The affine line on perfect `R`-algebras of characteristic `p`: it sends an algebra to its
underlying set. Natural maps `X ⟶ affineLine p R` are the regular functions on `X`. -/
abbrev affineLine (R : Type u) [CommRing R] : PerfectFpAlgCat.{w} p R ⥤ Type w :=
  ObjectProperty.ι _ ⋙ forget _

/-- The affine space with coordinates indexed by `ι` on perfect `R`-algebras of characteristic `p`:
it sends an algebra `S` to the set of functions `ι → S`. Natural maps `X ⟶ affineSpace p R ι` are
families of regular functions on `X` indexed by `ι`. -/
abbrev affineSpace (R : Type u) [CommRing R] (ι : Type v) :
    PerfectFpAlgCat.{w} p R ⥤ Type (max v w) :=
  ObjectProperty.ι _ ⋙ opOp (CommAlgCat.{w} R) ⋙ FunctorOfPoints.affineSpaceFunctor.{u, v, w} R ι

section AffineSpace

variable {p} {R : Type u} [CommRing R] {ι : Type v} {S T : PerfectFpAlgCat.{w} p R}

/-- The points of the affine space over `S` are the functions `ι → S`. Not `@[simp]`: `simp` already
unfolds the composite through `Functor.comp_obj`. -/
theorem affineSpace_obj : (affineSpace.{w} p R ι).obj S = (ι → S.obj) :=
  rfl

/-- A map `f : S ⟶ T` acts on the points of the affine space by `t ↦ f ∘ t`. Not `@[simp]`: `simp`
already unfolds the composite through `Functor.comp_map`. -/
theorem affineSpace_map_apply (f : S ⟶ T) (t : ι → S.obj) :
    (affineSpace.{w} p R ι).map f t = f.hom.hom ∘ t :=
  rfl

variable (p R ι) in
/-- **Affine space is corepresented by the perfection of the polynomial ring**: a map from the
perfection of `R[Xᵢ | i ∈ ι]` to `S` is determined by the images in `S` of the variables, which are
arbitrary. -/
noncomputable def affineSpaceCorepresentableBy [Fact p.Prime] :
    (affineSpace.{max u v} p R ι).CorepresentableBy
      ((perfection p R).obj (of R (MvPolynomial ι R))) where
  homEquiv {S} := ((perfectionAdjunction p R).homEquiv _ S).trans <|
    (ConcreteCategory.homEquiv (C := CommAlgCat R)).trans (MvPolynomial.aevalEquiv ι R S.obj).symm
  -- By definition, the coordinates of a point are the values at the variables of the adjoint map.
  homEquiv_comp {S _} g f := funext fun i ↦ (MvPolynomial.aevalEquiv_symm_apply _ i).trans <|
    (congrArg (fun φ : of R (MvPolynomial ι R) ⟶ _ ↦ φ.hom (MvPolynomial.X i))
      ((perfectionAdjunction p R).homEquiv_naturality_right f g)).trans <|
        congrArg g.hom.hom (MvPolynomial.aevalEquiv_symm_apply (S := S.obj)
          (((perfectionAdjunction p R).homEquiv _ S) f).hom i).symm

/-- The coordinates of the point of affine space given by a map `f` from the perfection of the
polynomial ring are the values of `f` at the images of the variables. Not `@[simp]`: `simp` unfolds
the functor `affineSpace` in the type of the left side. -/
theorem affineSpaceCorepresentableBy_homEquiv_apply [Fact p.Prime]
    {S : PerfectFpAlgCat.{max u v} p R}
    (f : (perfection p R).obj (of R (MvPolynomial ι R)) ⟶ S) (i : ι) :
    (affineSpaceCorepresentableBy p R ι).homEquiv f i = f.hom.hom
      (((perfectionAdjunction p R).unit.app (of R (MvPolynomial ι R))).hom (MvPolynomial.X i)) :=
  -- By definition, the left side is the value at `X i` of the adjoint map of `f`.
  (MvPolynomial.aevalEquiv_symm_apply _ i).trans <|
    congrArg (fun φ : of R (MvPolynomial ι R) ⟶ _ ↦ φ.hom (MvPolynomial.X i))
      ((perfectionAdjunction p R).homEquiv_unit _ _ f)

end AffineSpace

section Segment

/-! ### Joining two points of the affine line -/

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- **Two points of a principal open subset of the affine line are joined by an integral family.**
Let `K` be a perfect domain of characteristic `p`, and let `a` and `b` be elements of `K` at which
the values of the polynomial `f` are units. Then there are a perfect domain `S` over `K`, an element
`t` of `S` for which `f(t)` is a unit, and two retractions of `K → S` that send `t` to `a` and to
`b`. For `S` one takes the perfection of `K[X]` with `f` inverted, and for `t` the image of `X`. -/
theorem exists_isDomain_hom_apply_eq {K : PerfectFpAlgCat.{w} p R} [IsDomain K.obj] {a b : K.obj}
    {f : K.obj[X]} (ha : IsUnit (f.eval a)) (hb : IsUnit (f.eval b)) :
    ∃ (S : PerfectFpAlgCat.{w} p R) (_ : IsDomain S.obj) (i : K ⟶ S) (t : S.obj) (φ ψ : S ⟶ K),
      i ≫ φ = 𝟙 K ∧ i ≫ ψ = 𝟙 K ∧ φ.hom.hom t = a ∧ ψ.hom.hom t = b ∧
        IsUnit (f.eval₂ (i.hom.hom : K.obj →+* S.obj) t) := by
  -- `A` is the perfection of the localization `D` of `K[X]` at `f`.
  have hf : f ≠ 0 := by rintro rfl; simp at ha
  let D := Localization.Away f
  have : IsDomain D := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  let A : PerfectFpAlgCat.{w} p K.obj := (perfection p K.obj).obj (of K.obj D)
  have hp : (p : of K.obj D) = 0 := by
    rw [← map_natCast (algebraMap K.obj (of K.obj D)), K.property.natCast_eq_zero, map_zero]
  have hA : IsDomain A.obj := isDomain_perfection_obj (A := of K.obj D) <| by
    rw [hp, Ideal.span_singleton_zero]
    exact Ideal.isPrime_bot
  let η : D →ₐ[K.obj] A.obj := ((perfectionAdjunction p K.obj).unit.app (of K.obj D)).hom
  -- Evaluation at a point `c` at which `f` is invertible extends to `D` and to its perfection.
  have key (c : K.obj) (hc : IsUnit (f.eval c)) : ∃ φ : A ⟶ self K,
      φ.hom.hom (η (algebraMap K.obj[X] D Polynomial.X)) = c := by
    let e : D →ₐ[K.obj] K.obj := IsLocalization.liftAlgHom (M := Submonoid.powers f)
      (f := Polynomial.aeval c) <| by
        rintro ⟨_, n, rfl⟩
        simpa [← Polynomial.coe_aeval_eq_eval] using hc.pow n
    refine ⟨((perfectionAdjunction p K.obj).homEquiv (of K.obj D) (self K)).symm (ofHom e), ?_⟩
    have h := ((perfectionAdjunction p K.obj).homEquiv (of K.obj D) (self K)).apply_symm_apply
      (ofHom e)
    rw [Adjunction.homEquiv_unit] at h
    have hX := congr($(h).hom (algebraMap K.obj[X] D Polynomial.X))
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_ofHom] at hX
    exact hX.trans (by simp [e])
  obtain ⟨φ, hφ⟩ := key a ha
  obtain ⟨ψ, hψ⟩ := key b hb
  let F := perfectRestrictScalars (p := p) (algebraMap R K.obj)
  have hs (χ : A ⟶ self K) (s : A.obj) :
      (F.map χ ≫ inv (perfectStructureMap (self K))).hom.hom s = χ.hom.hom s := by
    have h := congr($(IsIso.hom_inv_id (perfectStructureMap (self K))).hom.hom (χ.hom.hom s))
    rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply] at h ⊢
    -- `F.map χ` is the function `χ`, and the structure map of `self K` is the identity of `K`.
    exact (congrArg (inv (perfectStructureMap (self K))).hom.hom
      (perfectStructureMap_hom_hom_apply (self K) _).symm).trans h
  refine ⟨F.obj A, hA, perfectStructureMap A, η (algebraMap K.obj[X] D Polynomial.X),
    F.map φ ≫ inv (perfectStructureMap (self K)), F.map ψ ≫ inv (perfectStructureMap (self K)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, perfectStructureMap_comp_map, IsIso.hom_inv_id]
  · rw [← Category.assoc, perfectStructureMap_comp_map, IsIso.hom_inv_id]
  · exact (hs φ _).trans hφ
  · exact (hs ψ _).trans hψ
  · have h : IsUnit (η (algebraMap K.obj[X] D f)) :=
      (IsLocalization.Away.algebraMap_isUnit f).map η
    have hf' : η (algebraMap K.obj[X] D f) =
        Polynomial.aeval (η (algebraMap K.obj[X] D Polynomial.X)) f := by
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply,
        Polynomial.aeval_X_left_apply]
    rw [hf', Polynomial.aeval_def] at h
    exact Polynomial.eval₂_congr (RingHom.ext fun c ↦
      (perfectStructureMap_hom_hom_apply A c).symm) rfl rfl ▸ h

end Segment

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- `k` as a perfect algebra over itself. -/
local notation "k₀" => ofPerfectRing (p := p) (S := k) (CharP.cast_eq_zero k p)

/-- **The perfect affine line and its point at infinity.** Let `k` be a perfect field of
characteristic `p`. There are perfect `k`-algebras `A` and `V` with `p`-radical maps
`iA : k[X] → A` and `iV : k⟦X⟧ → V`, so that `A` is the perfection of `k[t]` for `t = iA X`, and `V`
is the perfection of `k⟦s⟧` for `s = iV X`. The ring `V` is a valuation ring, with field of
fractions `E`. There are a map `α : A → E` with `α t * s = 1`, and points `a₀ : A → k` and
`v₀ : V → k` with `a₀ t = 0` and `v₀ s = 0`, such that whenever `x ∈ A` and `y ∈ V` agree in `E`,
then `a₀ x = v₀ y`. -/
theorem exists_affineLine_germ_infinity :
    ∃ (A V : PerfectFpAlgCat.{u} p k) (E : PerfectFpAlgCat.{u} p V.obj)
      (α : A ⟶ (perfectRestrictScalars (algebraMap k V.obj)).obj E)
      (a₀ : A ⟶ k₀) (v₀ : V ⟶ k₀) (iA : k[X] →ₐ[k] A.obj) (iV : k⟦X⟧ →ₐ[k] V.obj)
      (_ : IsDomain V.obj), IsPRadical (iA : k[X] →+* A.obj) p ∧
        IsPRadical (iV : k⟦X⟧ →+* V.obj) p ∧ ValuationRing V.obj ∧ IsFractionRing V.obj E.obj ∧
        α.hom.hom (iA Polynomial.X) * (perfectStructureMap E).hom.hom (iV PowerSeries.X) = 1 ∧
        a₀.hom.hom (iA Polynomial.X) = 0 ∧ v₀.hom.hom (iV PowerSeries.X) = 0 ∧
        ∀ x y, α.hom.hom x = (perfectStructureMap E).hom.hom y →
          a₀.hom.hom x = v₀.hom.hom y := by
  -- The characteristic `p` is not zero, because `x ↦ x ^ p` is injective on `k`.
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right fun h ↦
    zero_ne_one <| (PerfectRing.bijective_frobenius (R := k) (p := p)).1 (by simp [h])⟩
  -- The rings `V₀`, `A₀` and `E₀` underlying `V`, `A` and `E`.
  have : CharP k⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  let V₀ := PerfectClosure k⟦X⟧ p
  let A₀ := PerfectClosure k[X] p
  let iV : k⟦X⟧ →+* V₀ := PerfectClosure.of _ p
  let iA : k[X] →+* A₀ := PerfectClosure.of _ p
  have : IsDomain V₀ := IsPRadical.isDomain iV p
  have : ValuationRing V₀ := IsPRadical.valuationRing iV p
  let E₀ := FractionRing V₀
  have : PerfectRing E₀ p := IsFractionRing.perfectRing V₀ p
  let β : V₀ →+* E₀ := algebraMap V₀ E₀
  have hβ : Function.Injective β := IsFractionRing.injective V₀ E₀
  have : CharP E₀ p := charP_of_injective_ringHom hβ p
  have hβV : Function.Injective (β.comp iV) := hβ.comp (IsPRadical.injective iV p)
  obtain ⟨α₀, hα, hαC⟩ := exists_ringHom_mul_eq_one (p := p) iA
    ((map_ne_zero_iff (β.comp iV) hβV).2 PowerSeries.X_ne_zero)
  -- The same rings and maps in the category of perfect `k`-algebras.
  let _ : Algebra k V₀ := (iV.comp PowerSeries.C).toAlgebra
  let _ : Algebra k A₀ := (iA.comp Polynomial.C).toAlgebra
  let a₀ : A₀ →ₐ[k] k := { PerfectRing.lift iA (Polynomial.evalRingHom 0) p with
    commutes' _ := (PerfectRing.lift_comp_apply iA _ p _).trans Polynomial.eval_C }
  let v₀ : V₀ →ₐ[k] k := { PerfectRing.lift iV PowerSeries.constantCoeff p with
    commutes' c := (PerfectRing.lift_comp_apply iV _ p _).trans (PowerSeries.constantCoeff_C c) }
  let V : PerfectFpAlgCat.{u} p k := ⟨.of k V₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing V₀ p), CharP.cast_eq_zero V₀ p⟩⟩
  let A : PerfectFpAlgCat.{u} p k := ⟨.of k A₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing A₀ p), CharP.cast_eq_zero A₀ p⟩⟩
  let E : PerfectFpAlgCat.{u} p V.obj := ⟨.of V₀ E₀, isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing E₀ p), CharP.cast_eq_zero E₀ p⟩⟩
  let α : A.obj →ₐ[k] ((perfectRestrictScalars (algebraMap k V.obj)).obj E).obj :=
    { α₀ with commutes' := hαC }
  have hE (y : V₀) : (perfectStructureMap E).hom.hom y = β y :=
    perfectStructureMap_hom_hom_apply E y
  exact ⟨A, V, E, ObjectProperty.homMk
      (ofHom (Y := ((perfectRestrictScalars (algebraMap k V.obj)).obj E).obj) α),
    ObjectProperty.homMk (ofHom a₀), ObjectProperty.homMk (ofHom v₀),
    { iA with commutes' _ := rfl }, { iV with commutes' _ := rfl }, inferInstanceAs (IsDomain V₀),
    inferInstanceAs (IsPRadical iA p), inferInstanceAs (IsPRadical iV p),
    inferInstanceAs (ValuationRing V₀), inferInstanceAs (IsFractionRing V₀ E₀),
    (congrArg (α₀ (iA Polynomial.X) * ·) (hE _)).trans hα,
    (PerfectRing.lift_comp_apply iA _ p _).trans Polynomial.eval_X,
    (PerfectRing.lift_comp_apply iV _ p _).trans PowerSeries.constantCoeff_X,
    fun _ y hxy ↦ lift_evalRingHom_eq_lift_constantCoeff iA iV hβV hα hαC (hxy.trans (hE y))⟩

end TauCeti.CommAlgCat.PerfectFpAlgCat
