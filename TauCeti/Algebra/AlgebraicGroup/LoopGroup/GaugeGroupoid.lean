/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Descent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# The gauge groupoid of connections on the punctured formal disc

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`. For a commutative `k`-algebra `R`, a connection on the trivial `G`-torsor over the punctured
formal disc `Spec R⸨t⸩` is `d + A dt` with `A` a tangent vector in `Lie(G)(R⸨t⸩)`, and the loop
group `LG(R) = G(R⸨t⸩)` acts on these connections by gauge transformations
`gauge g A = Ad g A - (dg) g⁻¹`. Here `d/dt` is the relative derivative of `R⸨t⸩`, which kills
`R` (`TauCeti.relativeLaurentSeriesDerivation`).

The **gauge groupoid** of `G` over `R` is the action groupoid of this gauge action
(`Derivation.GaugeGroupoid`): an arrow `A ⟶ A'` is a loop `g ∈ LG(R)` with `gauge g A = A'`, and
the composite of `g` followed by `h` is `h * g`. A `k`-algebra map `f : R → S` commutes with
`d/dt` coefficientwise, so it induces a base-change functor from the gauge groupoid over `R` to
that over `S`, acting on loops as `LG(f)`. Base change is strictly functorial, so the gauge
groupoids form a functor `TauCeti.HopfAlgebra.gaugeGroupoidFunctor k H` from commutative
`k`-algebras, nonreduced ones included, to groupoids.

When `R` has no additive torsion, for instance when `R` is a `ℚ`-algebra, nonreduced ones
included, a constant of `d/dt` in `R⸨t⸩` lies in `R`. So the loops fixing the trivial connection
`d` are the constant loops, and the automorphism group of `d` in the gauge groupoid is `G(R)`.
Without this hypothesis it fails: over `𝔽_p` the nonconstant loop `t ^ p` of `𝔾ₘ` is horizontal.

The arrows of the gauge groupoid satisfy the fpqc sheaf condition in the coefficient algebra, in
the affine form of `TauCeti.HopfAlgebra.loopFaithfullyFlatDescentMulEquiv`, with no field or
characteristic hypothesis. For a faithfully flat `R`-algebra `S`, the arrows `a ⟶ b` over `R` are
the arrows between the base changes of `a` and `b` to `S` whose gauge transformation has equal
images in `LG(S ⊗[R] S)`. Over a finite product `∀ i, A i`, they are the families of arrows over
the factors. These two conditions are what makes the gauge groupoid functor a prestack: the
descent of the gauge transformation is that of loops, and the descended loop carries `a` to `b`
because base change along `R⸨t⸩ → S⸨t⸩`, respectively along the family of projections, is
injective on connections (`Derivation.GaugeGroupoid.exists_gauge_eq_and_map_map_eq`).

## Main definitions

* `TauCeti.HopfAlgebra.gaugeGroupoidFunctor k H`: the functor `R ↦` the gauge groupoid of `G`
  over `R⸨t⸩`, from commutative `k`-algebras to groupoids.

* `TauCeti.HopfAlgebra.constantLoopMulEquivAutZero R`: for `R` without additive torsion, the
  automorphism group of the trivial connection is `G(R)`, acting by constant loops.

* `TauCeti.HopfAlgebra.gaugeGroupoidHomFaithfullyFlatDescentEquiv R S`: for a faithfully flat
  `R`-algebra `S`, the arrows over `R` are the arrows over `S` satisfying the descent condition.

* `TauCeti.HopfAlgebra.gaugeGroupoidHomPiEquiv A`: the arrows over a finite product are the
  families of arrows over the factors.

## Main results

* `TauCeti.HopfAlgebra.gauge_gaugeGroupoidFunctor_map`: base change along `f : R → S` acts on
  gauge transformations as the loop group `LG(f)`.
* `TauCeti.HopfAlgebra.pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero`: for `R`
  without additive torsion, the loops fixing the trivial connection are the constant loops.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1 and §4.3, (4.5).
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, (1.2-7).
* [The Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H): the fpqc sheaf
  condition reduces to finite products and single faithfully flat coverings of affine schemes.
-/

public section

open CategoryTheory
open scoped LaurentSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [_root_.HopfAlgebra k H]

/-- **The gauge groupoid functor** of the affine group with coordinate Hopf algebra `H`: it sends
a commutative `k`-algebra `R` to the action groupoid of the gauge action of the loop group
`G(R⸨t⸩)` on connections `d + A dt` on the punctured formal disc over `R`, and a morphism
`f : R ⟶ S` to base change along `f` applied to the coefficients. -/
@[expose] noncomputable def gaugeGroupoidFunctor :
    CommAlgCat.{w} k ⥤ Grpd.{max v w, max v w} where
  obj R := Grpd.of ((relativeLaurentSeriesDerivation k R).GaugeGroupoid H)
  map f := Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom f.hom) _
    (relativeLaurentSeriesDerivation_mapAlgHom f.hom)
  map_id R := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (𝟙 R : R ⟶ R).hom = AlgHom.id k R⸨X⸩ := by
      ext; simp
    simp only [h]
    exact Derivation.GaugeGroupoid.map_id _ H
  map_comp f g := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (f ≫ g).hom =
        (HahnSeries.mapAlgHom g.hom).comp (HahnSeries.mapAlgHom f.hom) := by
      ext; simp
    simp only [h]
    exact (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).symm

/-- The gauge groupoid over `R` is that of the relative derivative of `R⸨t⸩`. -/
lemma gaugeGroupoidFunctor_obj (R : CommAlgCat.{w} k) :
    (gaugeGroupoidFunctor k H).obj R =
      Grpd.of ((relativeLaurentSeriesDerivation k R).GaugeGroupoid H) :=
  (rfl)

/-- For algebras given as types, base change along `f : R →ₐ[k] S` is the base change of gauge
groupoids along `f` applied to the coefficients. -/
lemma gaugeGroupoidFunctor_map_ofHom {R S : Type w} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) :
    (gaugeGroupoidFunctor k H).map (CommAlgCat.ofHom f) =
      Derivation.GaugeGroupoid.map (H := H) (HahnSeries.mapAlgHom f) _
        (relativeLaurentSeriesDerivation_mapAlgHom f) :=
  (rfl)

/-- Base change along `f : R ⟶ S` sends the connection `A` to `f ∘ A`, with `f` applied to the
coefficients. -/
@[simp]
lemma gaugeGroupoidFunctor_map_obj_objEquiv {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    ((gaugeGroupoidFunctor k H).map f).obj
        (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) A) =
      Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k S)
        (Derivation.mapValue (HahnSeries.mapAlgHom f.hom) A) :=
  Derivation.GaugeGroupoid.map_obj_objEquiv _ _ _ A

/-- Base change along `f : R ⟶ S` acts on gauge transformations as the loop group functor
`LG(f) : LG(R) → LG(S)`. -/
@[simp]
lemma gauge_gaugeGroupoidFunctor_map {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    {a b : (gaugeGroupoidFunctor k H).obj R} (x : a ⟶ b) :
    Derivation.GaugeGroupoid.gauge (((gaugeGroupoidFunctor k H).map f).map x) =
      (loopGroup k H).map f (Derivation.GaugeGroupoid.gauge x) :=
  Derivation.GaugeGroupoid.gauge_map _ _ _ x

section Stabilizer

variable {k H} (R : Type w) [CommRing R] [Algebra k R]

/-- The inclusion of constants `R → R⸨t⸩` is injective: under the coefficientwise algebra
structure it is `HahnSeries.C`. -/
private lemma toAlgHom_laurentSeries_injective :
    Function.Injective (IsScalarTower.toAlgHom k R R⸨X⸩) :=
  fun _ _ h => HahnSeries.C_injective h

/-- **Horizontal loops are constant** in the absence of additive torsion, for instance over a
`ℚ`-algebra, nonreduced ones included: the gauge stabilizer of the trivial connection `d` on the
punctured disc over `R` is the group `G(R)` of constant loops. -/
theorem pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero [IsAddTorsionFree R] :
    (relativeLaurentSeriesDerivation k R).pointGaugeStabilizer (H := H) 0 =
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom k R R⸨X⸩)).range := by
  ext g
  rw [Derivation.mem_pointGaugeStabilizer_zero_iff, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff (toAlgHom_laurentSeries_injective R), LinearMap.ext_iff]
  exact forall_congr' fun h => by
    simpa [HahnSeries.algebraMap_apply] using
      _root_.LaurentSeries.derivative_eq_zero_iff_exists_C (f := g.ofConv h)

/-- **The automorphisms of the trivial connection** `d` on the punctured disc over a ring `R`
without additive torsion are the constant loops: the automorphism group of `d` in the gauge
groupoid is `G(R)`. -/
noncomputable def constantLoopMulEquivAutZero [IsAddTorsionFree R] :
    WithConv (H →ₐ[k] R) ≃*
      Aut (Derivation.GaugeGroupoid.objEquiv (H := H) (relativeLaurentSeriesDerivation k R) 0) :=
  ((MonoidHom.ofInjective
      (AlgHom.mapValue_injective (R := k) (H := H) (toAlgHom_laurentSeries_injective R))).trans
    (MulEquiv.subgroupCongr
      (pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero R).symm)).trans
    (Derivation.GaugeGroupoid.stabilizerMulEquivAut _ 0)

/-- The automorphism of the trivial connection given by a point `g ∈ G(R)` is the constant
loop `g`. -/
@[simp]
theorem gauge_constantLoopMulEquivAutZero_hom [IsAddTorsionFree R] (g : WithConv (H →ₐ[k] R)) :
    Derivation.GaugeGroupoid.gauge (constantLoopMulEquivAutZero R g).asIso.hom =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) g := by
  simp [constantLoopMulEquivAutZero, MonoidHom.ofInjective_apply]

/-- The point of `G(R)` behind an automorphism `e` of the trivial connection is the constant loop
labelling `e`. -/
theorem mapValue_constantLoopMulEquivAutZero_symm_apply [IsAddTorsionFree R]
    (e : Aut (Derivation.GaugeGroupoid.objEquiv (H := H) (relativeLaurentSeriesDerivation k R) 0)) :
    AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) ((constantLoopMulEquivAutZero R).symm e) =
      Derivation.GaugeGroupoid.gauge e.asIso.hom := by
  rw [← gauge_constantLoopMulEquivAutZero_hom, MulEquiv.apply_symm_apply]

end Stabilizer

section Descent

/-! ### Descent of arrows -/

variable {k H}

section FaithfullyFlat

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] [Module.FaithfullyFlat R S]

/-- **Faithfully flat descent of gauge transformations.** For a faithfully flat `R`-algebra `S`,
base change identifies the arrows `a ⟶ b` of the gauge groupoid over `R` with the arrows between
the base changes of `a` and `b` to `S` whose gauge transformation satisfies the descent
condition: its two images in `LG(S ⊗[R] S)` agree. This is the sheaf condition on arrows of
`gaugeGroupoidFunctor k H` for the faithfully flat covering `Spec S → Spec R`. -/
noncomputable def gaugeGroupoidHomFaithfullyFlatDescentEquiv
    (a b : (relativeLaurentSeriesDerivation k R).GaugeGroupoid H) :
    (a ⟶ b) ≃
      {f : (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (IsScalarTower.toAlgHom k R S)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj a ⟶
          (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (IsScalarTower.toAlgHom k R S)) _
            (relativeLaurentSeriesDerivation_mapAlgHom _)).obj b //
        Derivation.GaugeGroupoid.gauge f ∈ loopDescentSubgroup k H ℤ R S} :=
  let φ := HahnSeries.mapAlgHom (Γ := ℤ) (IsScalarTower.toAlgHom k R S)
  have hinj : Function.Injective φ :=
    HahnSeries.mapAlgHom_injective (FaithfulSMul.algebraMap_injective R S)
  Equiv.ofBijective
    (fun f => ⟨(Derivation.GaugeGroupoid.map φ _
      (relativeLaurentSeriesDerivation_mapAlgHom _)).map f, by
      rw [Derivation.GaugeGroupoid.gauge_map, ← coe_loopFaithfullyFlatDescentMulEquiv_apply]
      exact SetLike.coe_mem _⟩)
    ⟨fun f f' h => Derivation.GaugeGroupoid.hom_ext <| AlgHom.mapValue_injective hinj <| by
        simpa only [Derivation.GaugeGroupoid.gauge_map] using
          congr_arg (fun f => Derivation.GaugeGroupoid.gauge f.val) h,
      fun ⟨f, hf⟩ => by
        obtain ⟨g, hg⟩ := (loopFaithfullyFlatDescentMulEquiv k ℤ R S).surjective ⟨_, hf⟩
        obtain ⟨f₀, -, hf₀⟩ := Derivation.GaugeGroupoid.exists_gauge_eq_and_map_map_eq
          (fun _ : Unit => φ) (fun _ => relativeLaurentSeriesDerivation k S)
          (fun _ => relativeLaurentSeriesDerivation_mapAlgHom _) (fun x y h => hinj (h ()))
          (fun _ => f) g (fun _ => by rw [← coe_loopFaithfullyFlatDescentMulEquiv_apply, hg])
        exact ⟨f₀, Subtype.ext (hf₀ ())⟩⟩

/-- The faithfully flat descent equivalence for arrows is base change along `R → S`. -/
@[simp]
theorem coe_gaugeGroupoidHomFaithfullyFlatDescentEquiv_apply
    {a b : (relativeLaurentSeriesDerivation k R).GaugeGroupoid H} (f : a ⟶ b) :
    (gaugeGroupoidHomFaithfullyFlatDescentEquiv R S a b f).val =
      (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (IsScalarTower.toAlgHom k R S)) _
        (relativeLaurentSeriesDerivation_mapAlgHom _)).map f :=
  (rfl)

/-- The gauge transformation of a descended arrow is the descent of the gauge transformation of
the arrow over `S`. -/
@[simp]
theorem gauge_gaugeGroupoidHomFaithfullyFlatDescentEquiv_symm_apply
    {a b : (relativeLaurentSeriesDerivation k R).GaugeGroupoid H}
    (f : {f : (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (IsScalarTower.toAlgHom k R S)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj a ⟶
          (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (IsScalarTower.toAlgHom k R S)) _
            (relativeLaurentSeriesDerivation_mapAlgHom _)).obj b //
        Derivation.GaugeGroupoid.gauge f ∈ loopDescentSubgroup k H ℤ R S}) :
    Derivation.GaugeGroupoid.gauge ((gaugeGroupoidHomFaithfullyFlatDescentEquiv R S a b).symm f) =
      (loopFaithfullyFlatDescentMulEquiv k ℤ R S).symm
        ⟨Derivation.GaugeGroupoid.gauge f.val, f.prop⟩ := by
  rw [MulEquiv.eq_symm_apply]
  ext1
  rw [coe_loopFaithfullyFlatDescentMulEquiv_apply, ← Derivation.GaugeGroupoid.gauge_map,
    ← coe_gaugeGroupoidHomFaithfullyFlatDescentEquiv_apply, Equiv.apply_symm_apply]

end FaithfullyFlat

section Pi

variable {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]

/-- **Arrows over a finite product.** The arrows `a ⟶ b` of the gauge groupoid over a finite
product `∀ i, A i` are the families of arrows between the base changes of `a` and `b` to the
factors. This is the sheaf condition on arrows of `gaugeGroupoidFunctor k H` for finite products;
for the empty family, any two connections over the zero ring are related by exactly one arrow. -/
noncomputable def gaugeGroupoidHomPiEquiv
    (a b : (relativeLaurentSeriesDerivation k (∀ i, A i)).GaugeGroupoid H) :
    (a ⟶ b) ≃ ∀ i,
      ((Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (Pi.evalAlgHom k A i)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj a ⟶
        (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (Pi.evalAlgHom k A i)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj b) :=
  let π i := HahnSeries.mapAlgHom (Γ := ℤ) (Pi.evalAlgHom k A i)
  have hinj (x y : (∀ i, A i)⸨X⸩) (h : ∀ i, π i x = π i y) : x = y := by
    ext n i
    simpa [π] using congr_arg (fun z : (A i)⸨X⸩ => z.coeff n) (h i)
  Equiv.ofBijective
    (fun f i => (Derivation.GaugeGroupoid.map (π i) _
      (relativeLaurentSeriesDerivation_mapAlgHom _)).map f)
    ⟨fun f f' h => Derivation.GaugeGroupoid.hom_ext <| (loopPiMulEquiv k ℤ A).injective <|
        funext fun i => by
          simpa only [Derivation.GaugeGroupoid.gauge_map, loopPiMulEquiv_apply_eq_mapValue] using
            congr_arg Derivation.GaugeGroupoid.gauge (congr_fun h i),
      fun f => by
        obtain ⟨f₀, -, hf₀⟩ := Derivation.GaugeGroupoid.exists_gauge_eq_and_map_map_eq
          π (fun i => relativeLaurentSeriesDerivation k (A i))
          (fun i => relativeLaurentSeriesDerivation_mapAlgHom _) hinj f
          ((loopPiMulEquiv k ℤ A).symm fun i => Derivation.GaugeGroupoid.gauge (f i))
          (fun i => by rw [← loopPiMulEquiv_apply_eq_mapValue, MulEquiv.apply_symm_apply])
        exact ⟨f₀, funext hf₀⟩⟩

/-- The decomposition of arrows over a finite product is base change to the factors. -/
@[simp]
theorem gaugeGroupoidHomPiEquiv_apply
    {a b : (relativeLaurentSeriesDerivation k (∀ i, A i)).GaugeGroupoid H} (f : a ⟶ b) (i : ι) :
    gaugeGroupoidHomPiEquiv A a b f i =
      (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (Pi.evalAlgHom k A i)) _
        (relativeLaurentSeriesDerivation_mapAlgHom _)).map f :=
  (rfl)

/-- The gauge transformation of the arrow assembled from a family of arrows over the factors is
the loop over the product assembled from their gauge transformations. -/
@[simp]
theorem gauge_gaugeGroupoidHomPiEquiv_symm_apply
    {a b : (relativeLaurentSeriesDerivation k (∀ i, A i)).GaugeGroupoid H}
    (f : ∀ i,
      ((Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (Pi.evalAlgHom k A i)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj a ⟶
        (Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom (Pi.evalAlgHom k A i)) _
          (relativeLaurentSeriesDerivation_mapAlgHom _)).obj b)) :
    Derivation.GaugeGroupoid.gauge ((gaugeGroupoidHomPiEquiv A a b).symm f) =
      (loopPiMulEquiv k ℤ A).symm fun i => Derivation.GaugeGroupoid.gauge (f i) := by
  rw [MulEquiv.eq_symm_apply]
  funext i
  rw [loopPiMulEquiv_apply_eq_mapValue, ← Derivation.GaugeGroupoid.gauge_map,
    ← gaugeGroupoidHomPiEquiv_apply, Equiv.apply_symm_apply]

end Pi

end Descent

end TauCeti.HopfAlgebra
