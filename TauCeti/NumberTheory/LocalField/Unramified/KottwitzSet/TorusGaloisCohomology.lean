/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NewtonKernel
import TauCeti.Algebra.AlgebraicGroup.Torus.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# The Galois cohomology of a torus inside `B(T)`

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, and `T` a torus
over `E`, which may be ramified. The valuation ring of `E^{ur}` is a henselian discrete valuation
ring with algebraically closed residue field, so `H¹(E^{ur}, T)` is trivial by Steinberg's theorem.
By inflation–restriction every class of the Galois cohomology group `H¹(E, T)` is therefore
unramified, that is, inflation

`H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)`

is an isomorphism. Its inverse, followed by the evaluation of a cocycle at the arithmetic Frobenius,
is a homomorphism

`H¹(E, T) → B(T)`

to Kottwitz's group of `σ`-conjugacy classes. It is injective, and its image is the set of classes
with trivial Newton point, which is the torsion subgroup of `B(T)`.

## Main definitions

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `unramifiedH1MulEquivGaloisH1`: the inflation isomorphism from `H¹(Gal(E^{ur}/E), T(E^{ur}))` to
  `H¹(E, T)`.
* `galoisH1ToKottwitzSet`: the homomorphism from `H¹(E, T)` to `B(T)`.
* `galoisH1MulEquivTorsion`: the isomorphism of `H¹(E, T)` with the torsion subgroup of `B(T)`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.infl_unramified_bijective`: every class in `H¹(E, T)` is
  inflated from exactly one class of the maximal unramified extension.
* `galoisH1ToKottwitzSet_infl`: the map to `B(T)` on an inflated class is the evaluation at the
  Frobenius.
* `galoisH1ToKottwitzSet_injective`: the map to `B(T)` is injective.
* `range_galoisH1ToKottwitzSet`: the image of the map to `B(T)` is the Newton kernel, and
  `range_galoisH1ToKottwitzSet_eq_torsion`: it is the torsion subgroup.
* `mapDomain_galoisH1ToKottwitzSet`: the map to `B(T)` is natural in `T`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§1–2.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
-/

public section

open ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Every class in `H¹(E, T)` is unramified**, for a torus `T` over a nonarchimedean local field
`E`: the inflation map `H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)` is bijective. The torus need not
split over `E^{ur}`. -/
theorem _root_.TauCeti.torusCommHopfAlgProperty.infl_unramified_bijective
    {T : FiniteTypeCommHopfAlgCat.{u, u} E} (hT : torusCommHopfAlgProperty E T)
    (τ : Unramified E →ₐ[E] SeparableClosure E) :
    Function.Bijective (GaloisPoints.infl T τ) :=
  hT.infl_bijective_of_isAlgClosed_residueField 𝒪[Unramified E] τ

variable (T : TorusCommHopfAlgCat.{u} E)

variable (E) in
/-- An embedding of `E^{ur}` into the separable closure of `E`. -/
private noncomputable def unramifiedEmbedding : Unramified E →ₐ[E] SeparableClosure E :=
  have : Algebra.IsSeparable E (Unramified E) := IsGalois.to_isSeparable
  IsSepClosed.lift

/-- **The inflation isomorphism** `H¹(Gal(E^{ur}/E), T(E^{ur})) ≃ H¹(E, T)` for a torus `T` over a
nonarchimedean local field `E`. -/
noncomputable def unramifiedH1MulEquivGaloisH1 :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E)) ≃* GaloisH1 E T.obj :=
  MulEquiv.ofBijective (GaloisPoints.inflHom T.obj (unramifiedEmbedding E)) <| by
    simpa only [funext (GaloisPoints.inflHom_apply _)] using
      T.property.infl_unramified_bijective (unramifiedEmbedding E)

/-- The inflation isomorphism is the inflation map along any embedding of `E^{ur}` into the
separable closure of `E`. -/
theorem unramifiedH1MulEquivGaloisH1_apply (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    unramifiedH1MulEquivGaloisH1 T x = GaloisPoints.infl T.obj τ x := by
  rw [GaloisPoints.infl_eq τ (unramifiedEmbedding E)]
  exact GaloisPoints.inflHom_apply _ x

/-- **From the Galois cohomology of a torus to `B(T)`.** The homomorphism `H¹(E, T) → B(T)` sends
the inflation of the class of a cocycle `c` of `Gal(E^{ur}/E)` to the `σ`-conjugacy class of the
value of `c` at the arithmetic Frobenius. -/
noncomputable def galoisH1ToKottwitzSet : GaloisH1 E T.obj →* KottwitzSet E T.obj :=
  (nonabelianH1ToKottwitzSetHom E T.obj).comp (unramifiedH1MulEquivGaloisH1 T).symm.toMonoidHom

/-- The map to `B(T)` on an inflated class, for any embedding of `E^{ur}` into the separable closure
of `E`. -/
@[simp]
theorem galoisH1ToKottwitzSet_infl (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    galoisH1ToKottwitzSet T (GaloisPoints.infl T.obj τ x) =
      nonabelianH1ToKottwitzSet E T.obj x := by
  rw [← unramifiedH1MulEquivGaloisH1_apply, galoisH1ToKottwitzSet, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply,
    nonabelianH1ToKottwitzSetHom_apply]

/-- **`H¹(E, T) → B(T)` is injective** for a torus `T`. -/
theorem galoisH1ToKottwitzSet_injective : Function.Injective (galoisH1ToKottwitzSet T) := by
  intro x y h
  obtain ⟨x, rfl⟩ := (T.property.infl_unramified_bijective (unramifiedEmbedding E)).surjective x
  obtain ⟨y, rfl⟩ := (T.property.infl_unramified_bijective (unramifiedEmbedding E)).surjective y
  rw [galoisH1ToKottwitzSet_infl, galoisH1ToKottwitzSet_infl] at h
  rw [nonabelianH1ToKottwitzSet_injective E _ h]

/-- **The image of `H¹(E, T)` in `B(T)`** is the set of classes with trivial Newton morphism. See
Kottwitz, *B(G) for all local and global fields*, §1.3.3. -/
theorem range_galoisH1ToKottwitzSet :
    Set.range (galoisH1ToKottwitzSet T) = KottwitzSet.newtonKernel E T.obj := by
  rw [← range_nonabelianH1ToKottwitzSet,
    ← (T.property.infl_unramified_bijective (unramifiedEmbedding E)).surjective.range_comp]
  exact congrArg _ (funext (galoisH1ToKottwitzSet_infl T _))

/-- The image of `H¹(E, T)` in `B(T)` is the torsion subgroup. -/
theorem range_galoisH1ToKottwitzSet_eq_torsion :
    (galoisH1ToKottwitzSet T).range = CommGroup.torsion (KottwitzSet E T.obj) := by
  rw [← range_nonabelianH1ToKottwitzSetHom, galoisH1ToKottwitzSet, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (unramifiedH1MulEquivGaloisH1 T).symm.surjective,
    ← MonoidHom.range_eq_map]

/-- **The Galois cohomology of a torus is the torsion of `B(T)`.** The isomorphism is the map
`galoisH1ToKottwitzSet`. -/
noncomputable def galoisH1MulEquivTorsion :
    GaloisH1 E T.obj ≃* CommGroup.torsion (KottwitzSet E T.obj) :=
  (unramifiedH1MulEquivGaloisH1 T).symm.trans (nonabelianH1MulEquivTorsion E T.obj)

@[simp]
theorem coe_galoisH1MulEquivTorsion_apply (x : GaloisH1 E T.obj) :
    (galoisH1MulEquivTorsion T x : KottwitzSet E T.obj) = galoisH1ToKottwitzSet T x := by
  rw [galoisH1MulEquivTorsion, MulEquiv.trans_apply, coe_nonabelianH1MulEquivTorsion_apply,
    galoisH1ToKottwitzSet, MonoidHom.comp_apply, nonabelianH1ToKottwitzSetHom_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

@[simp]
theorem galoisH1ToKottwitzSet_galoisH1MulEquivTorsion_symm
    (x : CommGroup.torsion (KottwitzSet E T.obj)) :
    galoisH1ToKottwitzSet T ((galoisH1MulEquivTorsion T).symm x) = x := by
  rw [← coe_galoisH1MulEquivTorsion_apply, MulEquiv.apply_symm_apply]

/-- **Naturality in the torus.** A homomorphism `T' → T` of tori over `E`, given by a morphism `φ`
of coordinate rings, commutes with the maps from Galois cohomology to `B(T')` and `B(T)`. -/
theorem mapDomain_galoisH1ToKottwitzSet {T T' : TorusCommHopfAlgCat.{u} E}
    (φ : T.obj →ₐc[E] T'.obj) (x : GaloisH1 E T'.obj) :
    AlgHom.TwistedConjClasses.mapDomain _ φ (galoisH1ToKottwitzSet T' x) =
      galoisH1ToKottwitzSet T (GaloisH1.map φ x) := by
  obtain ⟨x, rfl⟩ := (T'.property.infl_unramified_bijective (unramifiedEmbedding E)).surjective x
  rw [galoisH1ToKottwitzSet_infl, GaloisH1.map_def, GaloisPoints.map_infl,
    galoisH1ToKottwitzSet_infl, mapDomain_nonabelianH1ToKottwitzSet]

end TauCeti.MaxUnramifiedCompletion
